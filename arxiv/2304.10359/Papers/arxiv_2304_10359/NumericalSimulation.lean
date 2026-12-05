module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yankai Lin, Michelle S. Chong, Carlos
   Murguia, "Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares
   Programming", arXiv:2304.10359 (v1), https://arxiv.org/abs/2304.10359v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10359.InvariantSetAnalysis
public import Papers.arxiv_2304_10359.SecondarySynthesis

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Numerical Simulation and Exact Rational SOS Certificates

This module formalizes Section VI (`\label{sec5}`, lines 366–389, Eq. `(20)` `\label{example1}`,
and Fig. 2 `\label{figsimu}`) of Yankai Lin, Michelle S. Chong, and Carlos Murguia, *Secondary
Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares Programming*
(`arXiv:2304.10359v1`), under standard Lean axioms:

1. **System `(20)`**: cubic plant `example20Plant`, zero primary controller `example20Primary`,
   `example20Cs = [1]`, `example20Eu = [0, 1]ᵀ`, polynomial realizations `example20DriftPoly`,
   `example20InputMatrixPoly`, `example20XsPoly`, `T(x) = -x₁² - x₂²` (`{0}`),
   `s(x) = 1.3 - x₁² - x₂²`, and `h_s(x₂) = -0.31761 x₂³ - 1.2534 x₂`.
2. **Printed-attack counterexample (`root.tex:374`)**: under `1 - a₁² + a₂² ≥ 0`, both
   primary-only and secondary-controlled systems fail safety for `s` and `s + 0.19` along
   `φ(t) = [0, t]ᵀ` (`example20_printed_attack_unsafe`).
3. **Primary relaxed SOS (`V₁`, `γ = 0.19`)**: under repaired `1 - a₁² - a₂² ≥ 0`,
   `polySublevelOne example20V1` escapes `S` (`example20_V1_not_subset_safe`), while an exact
   rational `IsPrimarySafetySOSCert` proves `R_a ⊆ {s + 0.19 ≥ 0}`.
4. **Secondary synthesis and ellipsoid (`h_s`, `V₂`, `P₂`)**: under `1 - a₁² - a₂² ≥ 0`, an exact
   `IsSecondarySynthesisSOSCert` proves `R̃_a ⊆ S`, `IsSafeDrivenSystem`, and `{V₂ ≤ 1} ⊆ S`,
   and `P₂ = diag(0.8881, 2.669) ≻ 0` satisfies `IsRepairedEllipsoidSynthesisSOSCert` (`λ₅ = 1`).

## Main declarations

- `Papers.arxiv_2304_10359.example20Plant`, `isRegularControlPlant_example20Plant`,
  `example20Primary`, `example20Cs`, `example20Eu`, `example20DriftPoly`,
  `example20InputMatrixPoly`, `example20XsPoly`, `example20_drift_eq`, `example20_inputMatrix_eq`,
  `example20_xs_eq`, `example20InitPoly`, `example20_initSet_eq_singleton_zero`,
  `example20SafePoly`, `example20PrintedAttackPoly`, `example20RepairedAttackPoly`, `example20Hs`.
- `Papers.arxiv_2304_10359.example20_printed_attack_unsafe`,
  `Papers.arxiv_2304_10359.example20_printed_attack_reachable_not_subset`.
- `Papers.arxiv_2304_10359.example20V1`, `example20_V1_not_subset_safe`, `lam1_V1`, `lam2_V1`,
  `lam3_V1`, `lam4_V1`, `example20_primary_relaxed_sosCert`.
- `Papers.arxiv_2304_10359.example20V2`, `lam1_V2`, `lam2_V2`, `lam3_V2`, `lam4_V2`,
  `example20_secondary_sosCert`, `example20P2`, `example20_secondary_ellipsoidCert`.

## Source correspondence & errata

Corresponds to `arXiv:2304.10359v1` (`root.tex`, Section VI
`\label{sec5}`, lines 366–389, Eq. `(20)`, Fig. 2). In `root.tex:374`, the printed attack
constraint `1 - a₁² + a₂² ≥ 0` allows unbounded `a₂`, rendering both primary and secondary
systems unsafe for `s` and `s + 0.19` (`example20_printed_attack_unsafe`); replacing it with
`1 - a₁² - a₂² ≥ 0` restores the SOS certificates above. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_10359

/-! ### Sum-of-squares and finite-index algebraic helpers -/

private lemma funext_fin2 {α : Type*} {f g : Fin (2 + 0) → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma continuous_fin3 {f : ℝ → Fin (2 + 1) → ℝ}
    (h0 : Continuous fun t ↦ f t (Fin.castAdd 1 0))
    (h1 : Continuous fun t ↦ f t (Fin.castAdd 1 1))
    (h2 : Continuous fun t ↦ f t (Fin.natAdd 2 0)) : Continuous f := by
  refine continuous_pi fun j ↦ ?_; fin_cases j
  · exact h0
  · exact h1
  · exact h2

private lemma sum_fin_two_zero {M : Type*} [AddCommMonoid M] (f : Fin (2 + 0) → M) :
    ∑ i : Fin (2 + 0), f i = f 0 + f 1 := Fin.sum_univ_two f

private lemma isSumSq_const_nonneg {σ : Type*} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial σ ℝ) := by
  have hC : (MvPolynomial.C r : MvPolynomial σ ℝ) =
      MvPolynomial.C (Real.sqrt r) * MvPolynomial.C (Real.sqrt r) := by
    rw [← map_mul, Real.mul_self_sqrt hr]
  rw [hC]; exact IsSumSq.mul_self _

private lemma isSumSq_of_pos_mul_eq {σ : Type*} (N : ℝ) (hN : 0 < N)
    {P Q : MvPolynomial σ ℝ} (hPQ : MvPolynomial.C N * P = Q) (hQ : IsSumSq Q) :
    IsSumSq P := by
  have hP : P = MvPolynomial.C N⁻¹ * Q := by
    rw [← hPQ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hN.ne', map_one, one_mul]
  rw [hP]; exact (isSumSq_const_nonneg (inv_nonneg.mpr hN.le)).mul hQ

private lemma isSumSq_nsmul_sq {σ : Type*} (c : ℕ) (q : MvPolynomial σ ℝ) :
    IsSumSq (c • q ^ 2) := by
  rw [nsmul_eq_mul, sq, ← map_natCast MvPolynomial.C c]
  exact (isSumSq_const_nonneg (Nat.cast_nonneg c)).mul (IsSumSq.mul_self q)

private lemma c_mul_c_eq {σ : Type*} (c r n : ℝ) (h : c * r = n) :
    MvPolynomial.C c * MvPolynomial.C r = (MvPolynomial.C n : MvPolynomial σ ℝ) := by
  rw [← map_mul, h]

private lemma c_mul_prod_of_sq {σ : Type*} (N M : ℝ) (hN : N = M * M)
    (a b : MvPolynomial σ ℝ) :
    MvPolynomial.C N * (a * b) = (MvPolynomial.C M * a) * (MvPolynomial.C M * b) := by
  rw [hN, map_mul]; ring

private lemma pderiv_sq_self {n : ℕ} (i : Fin n) :
    MvPolynomial.pderiv i (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) ℝ) =
      2 * MvPolynomial.X i := by
  rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one, two_mul]

private lemma pderiv_sq_ne {n : ℕ} {i j : Fin n} (hij : j ≠ i) :
    MvPolynomial.pderiv i (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ) = 0 := by
  rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hij, zero_mul, mul_zero, add_zero]

private lemma pderiv_diag_quad_0 (a b : ℝ) :
    MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 1 ^ 2) =
      MvPolynomial.C (2 * a) * MvPolynomial.X 0 := by
  rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, pderiv_sq_self,
    pderiv_sq_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
    ← map_ofNat MvPolynomial.C 2, ← mul_assoc, ← map_mul, mul_comm a 2]

private lemma pderiv_diag_quad_1 (a b : ℝ) :
    MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 1 ^ 2) =
      MvPolynomial.C (2 * b) * MvPolynomial.X 1 := by
  rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    pderiv_sq_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_sq_self, mul_zero, zero_add,
    ← map_ofNat MvPolynomial.C 2, ← mul_assoc, ← map_mul, mul_comm b 2]

/-! ### System setup and polynomial realizations -/

section SystemSetup

/-- Two-state cubic nonlinear control plant `ẋ₁ = -x₁ + x₂ + u₁`, `ẋ₂ = -x₂ - x₁² x₂ + u₂`,
with measured output `y = [x₂]`. -/
def example20Plant : ControlPlant 2 1 2 where
  fp xp := ![-xp 0 + xp 1, -xp 1 - xp 0 ^ 2 * xp 1]
  gp _ := 1
  hp xp := ![xp 1]

theorem example20Plant_fp (xp : Fin 2 → ℝ) :
    example20Plant.fp xp = ![-xp 0 + xp 1, -xp 1 - xp 0 ^ 2 * xp 1] := by rfl
theorem example20Plant_gp (xp : Fin 2 → ℝ) : example20Plant.gp xp = 1 := by rfl
theorem example20Plant_hp (xp : Fin 2 → ℝ) : example20Plant.hp xp = ![xp 1] := by rfl

/-- `example20Plant` satisfies `IsRegularControlPlant`. -/
theorem isRegularControlPlant_example20Plant : IsRegularControlPlant example20Plant := by
  rw [isRegularControlPlant_iff]
  refine ⟨continuous_pi fun i ↦ ?_, by ext i; rw [example20Plant_fp]; fin_cases i <;> simp, ?_⟩
  · fin_cases i
    · simp only [example20Plant_fp]; exact ((continuous_apply 0).neg).add (continuous_apply 1)
    · simp only [example20Plant_fp]
      exact ((continuous_apply 1).neg).sub (((continuous_apply 0).pow 2).mul (continuous_apply 1))
  · rw [show example20Plant.gp = fun _ ↦ 1 from funext example20Plant_gp]; exact continuous_const

/-- Zero primary controller (`n_c = 0`), with primary closed-loop drift absorbed into
`example20Plant.fp`. -/
def example20Primary : DynamicPrimaryController 0 1 2 where
  fc _ _ := 0
  hc _ := 0

theorem example20Primary_fc (xc : Fin 0 → ℝ) (y : Fin 1 → ℝ) :
    example20Primary.fc xc y = 0 := by rfl
theorem example20Primary_hc (xc : Fin 0 → ℝ) : example20Primary.hc xc = 0 := by rfl

/-- Secondary sensor selection matrix `C_s = [1]` selecting `x_s = x₂`. -/
def example20Cs : Matrix (Fin 1) (Fin 1) ℝ := 1
theorem example20Cs_def : example20Cs = 1 := by rfl

/-- Secondary actuator distribution matrix `E_u = [0, 1]ᵀ` injecting `h_s(x₂)` into `ẋ₂`. -/
def example20Eu : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
theorem example20Eu_def : example20Eu = Matrix.of ![![0], ![1]] := by rfl

/-- Polynomial drift vector field `f(x, a) = [-x₁ + x₂ + a₁, -x₂ - x₁² x₂ + a₂]ᵀ`. -/
noncomputable def example20DriftPoly :
    Fin (2 + 0) → MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ :=
  ![-MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1) +
      MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)),
    -MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inl 0) ^ 2 * MvPolynomial.X (Sum.inl 1) +
      MvPolynomial.X (Sum.inr (Fin.castAdd 1 1))]
theorem example20DriftPoly_def : example20DriftPoly =
    ![-MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1) +
        MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)),
      -MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inl 0) ^ 2 * MvPolynomial.X (Sum.inl 1) +
        MvPolynomial.X (Sum.inr (Fin.castAdd 1 1))] := by rfl

/-- Polynomial secondary input matrix `g(x) = [0, 1]ᵀ`. -/
noncomputable def example20InputMatrixPoly :
    Matrix (Fin (2 + 0)) (Fin 1) (MvPolynomial (Fin (2 + 0)) ℝ) := Matrix.of ![![0], ![1]]
theorem example20InputMatrixPoly_def :
    example20InputMatrixPoly = Matrix.of ![![0], ![1]] := by rfl

/-- Polynomial secondary measurement map `x_s(x) = [x₂]`. -/
noncomputable def example20XsPoly : Fin 1 → MvPolynomial (Fin (2 + 0)) ℝ := ![MvPolynomial.X 1]
theorem example20XsPoly_def : example20XsPoly = ![MvPolynomial.X 1] := by rfl

/-- Exact polynomial realization of `interconnectedDrift example20Plant example20Primary`. -/
theorem example20_drift_eq :
    ∀ x a, interconnectedDrift example20Plant example20Primary x a =
      evalPolyField example20DriftPoly x a := by
  intro x a; refine funext_fin2 ?_ ?_ <;>
  · rw [interconnectedDrift_def, evalPolyField_apply, example20DriftPoly_def]
    simp [Fin.addCases, example20Plant_fp, example20Plant_gp, example20Primary_hc,
      plantState_apply, actuatorAttack_apply]

/-- Exact polynomial realization of `interconnectedInputMatrix example20Plant example20Eu`. -/
theorem example20_inputMatrix_eq :
    ∀ x, interconnectedInputMatrix example20Plant example20Eu x =
      evalPolyMatrix example20InputMatrixPoly x := by
  intro x; ext i j; fin_cases j
  have hc : (fun ip ↦ interconnectedInputMatrix example20Plant example20Eu x ip 0) =
      fun ip ↦ evalPolyMatrix example20InputMatrixPoly x ip 0 := by
    refine funext_fin2 ?_ ?_ <;>
    · rw [interconnectedInputMatrix_def, evalPolyMatrix_apply, example20InputMatrixPoly_def]
      simp [Fin.addCases, example20Plant_gp, example20Eu_def]
  exact congrFun hc i

/-- Exact polynomial realization of the secondary measurement `x_s = C_s h_p(x_p)`. -/
theorem example20_xs_eq :
    ∀ x, secondaryMeasurement example20Plant example20Cs (plantState x) =
      evalPolyVec example20XsPoly x := by
  intro x; ext i; fin_cases i
  rw [secondaryMeasurement_apply, evalPolyVec_apply, example20XsPoly_def]
  simp [example20Plant_hp, example20Cs_def, plantState_apply]

/-- Initial set polynomial `T(x) = -x₁² - x₂²`. -/
noncomputable def example20InitPoly : MvPolynomial (Fin (2 + 0)) ℝ :=
  -(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
theorem example20InitPoly_def :
    example20InitPoly = -(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by rfl

/-- The initial set `{x | T(x) ≥ 0}` is the singleton `{0}`. -/
theorem example20_initSet_eq_singleton_zero : polySuperlevelSet example20InitPoly = {0} := by
  ext x; rw [mem_polySuperlevelSet_iff, Set.mem_singleton_iff, example20InitPoly_def]
  simp only [map_neg, map_add, map_pow, MvPolynomial.eval_X, neg_nonneg]
  constructor
  · intro hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact funext_fin2 hx0 hx1
  · rintro rfl; norm_num

/-- Safe set polynomial `s(x) = 1.3 - x₁² - x₂²`. -/
noncomputable def example20SafePoly : MvPolynomial (Fin (2 + 0)) ℝ :=
  MvPolynomial.C (13 / 10) - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
theorem example20SafePoly_def : example20SafePoly =
    MvPolynomial.C (13 / 10) - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by rfl

/-- Printed attack constraint polynomial `A(a) = 1 - a₁² + a₂²`. -/
noncomputable def example20PrintedAttackPoly : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ :=
  1 - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)) ^ 2 +
    MvPolynomial.X (Sum.inr (Fin.castAdd 1 1)) ^ 2
theorem example20PrintedAttackPoly_def : example20PrintedAttackPoly =
    1 - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)) ^ 2 +
      MvPolynomial.X (Sum.inr (Fin.castAdd 1 1)) ^ 2 := by rfl

/-- Repaired norm-bounded attack constraint polynomial `A_rep(a) = 1 - a₁² - a₂²`. -/
noncomputable def example20RepairedAttackPoly : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ :=
  1 - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)) ^ 2 -
    MvPolynomial.X (Sum.inr (Fin.castAdd 1 1)) ^ 2
theorem example20RepairedAttackPoly_def : example20RepairedAttackPoly =
    1 - MvPolynomial.X (Sum.inr (Fin.castAdd 1 0)) ^ 2 -
      MvPolynomial.X (Sum.inr (Fin.castAdd 1 1)) ^ 2 := by rfl

/-- Synthesized cubic secondary controller `h_s(x₂) = -0.31761 x₂³ - 1.2534 x₂`. -/
noncomputable def example20Hs : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![MvPolynomial.C (-31761 / 100000) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C (-6267 / 5000) * MvPolynomial.X 0]
theorem example20Hs_def : example20Hs =
    ![MvPolynomial.C (-31761 / 100000) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (-6267 / 5000) * MvPolynomial.X 0] := by rfl

end SystemSetup

/-! ### Printed-attack counterexample (`1 - a₁² + a₂² ≥ 0`) -/

section PrintedAttackCounterexample

private lemma example20_printed_trajectory_deriv_pi (φ : ℝ → Fin (2 + 0) → ℝ)
    (hφ : φ = fun t ↦ ![0, t]) : ∀ t, HasDerivWithinAt φ ![0, 1] (Set.Ici 0) t := by
  intro t; subst hφ; rw [hasDerivWithinAt_pi]; intro i
  have h0 : HasDerivWithinAt (fun τ : ℝ ↦ (![0, τ] : Fin 2 → ℝ) 0) ((![0, 1] : Fin 2 → ℝ) 0)
      (Set.Ici 0) t := by simpa using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
  have h1 : HasDerivWithinAt (fun τ : ℝ ↦ (![0, τ] : Fin 2 → ℝ) 1) ((![0, 1] : Fin 2 → ℝ) 1)
      (Set.Ici 0) t := by
    change HasDerivWithinAt (fun τ : ℝ ↦ τ) 1 (Set.Ici 0) t
    exact hasDerivWithinAt_id t (Set.Ici 0)
  fin_cases i
  · exact h0
  · exact h1

private lemma example20_traj_two_not_mem_safe_relaxed :
    (![0, (2 : ℝ)] : Fin (2 + 0) → ℝ) ∉
      polySuperlevelSet (example20SafePoly + MvPolynomial.C (19 / 100)) := by
  rw [mem_polySuperlevelSet_iff, example20SafePoly_def]
  simp only [map_add, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma example20_traj_two_not_mem_safe :
    (![0, (2 : ℝ)] : Fin (2 + 0) → ℝ) ∉ polySuperlevelSet example20SafePoly := by
  intro hmem; apply example20_traj_two_not_mem_safe_relaxed
  rw [mem_polySuperlevelSet_iff, map_add, MvPolynomial.eval_C]
  rw [mem_polySuperlevelSet_iff] at hmem; linarith

/-- Under the printed attack constraint `1 - a₁² + a₂² ≥ 0`, both the primary-only and
secondary-controlled systems with `example20Hs` fail safety for both `example20SafePoly` and
`example20SafePoly + C (19 / 100)` along the polynomial trajectory `φ(t) = [0, t]ᵀ`. -/
theorem example20_printed_attack_unsafe :
    ¬ IsSafeDrivenSystem (interconnectedDrift example20Plant example20Primary)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly)
        (polySuperlevelSet example20SafePoly) ∧
      ¬ IsSafeDrivenSystem (interconnectedDrift example20Plant example20Primary)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly)
        (polySuperlevelSet (example20SafePoly + MvPolynomial.C (19 / 100))) ∧
      ¬ IsSafeDrivenSystem
        (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
          example20Hs)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly)
        (polySuperlevelSet example20SafePoly) ∧
      ¬ IsSafeDrivenSystem
        (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
          example20Hs)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly)
        (polySuperlevelSet (example20SafePoly + MvPolynomial.C (19 / 100))) := by
  let φ : ℝ → Fin (2 + 0) → ℝ := fun t ↦ ![0, t]
  let aPri : ℝ → Fin (2 + 1) → ℝ := fun t ↦ ![-t, 1 + t, 0]
  let aSec : ℝ → Fin (2 + 1) → ℝ := fun t ↦
    ![-t, 1 + t + (31761 / 100000) * t ^ 3 + (6267 / 5000) * t, 0]
  have hφ0 : φ 0 ∈ polySuperlevelSet example20InitPoly := by
    rw [example20_initSet_eq_singleton_zero, Set.mem_singleton_iff]; exact funext_fin2 rfl rfl
  have haPri_0 : ∀ t, aPri t (Fin.castAdd 1 0) = -t := fun _ ↦ rfl
  have haPri_1 : ∀ t, aPri t (Fin.castAdd 1 1) = 1 + t := fun _ ↦ rfl
  have haSec_0 : ∀ t, aSec t (Fin.castAdd 1 0) = -t := fun _ ↦ rfl
  have haSec_1 : ∀ t, aSec t (Fin.castAdd 1 1) =
      1 + t + (31761 / 100000) * t ^ 3 + (6267 / 5000) * t := fun _ ↦ rfl
  have haPri_cont : Continuous aPri :=
    continuous_fin3 continuous_id.neg (continuous_const.add continuous_id) continuous_const
  have haSec_cont : Continuous aSec := continuous_fin3 continuous_id.neg
    (((continuous_const.add continuous_id).add (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul continuous_id)) continuous_const
  have hadmPri : IsAdmissibleDrivenTrajectory
      (interconnectedDrift example20Plant example20Primary)
      (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly)
      φ aPri := by
    rw [isAdmissibleDrivenTrajectory_iff]
    refine ⟨hφ0, fun t ht ↦ ?_,
      fun T _ ↦ (isCompact_Icc.image haPri_cont).isBounded, fun t _ ↦ ?_⟩
    · rw [mem_polyAttackRelation_iff, example20PrintedAttackPoly_def]
      simp only [evalStateAttack_add, evalStateAttack_sub, evalStateAttack_one,
        evalStateAttack_pow, evalStateAttack_X_inr, haPri_0, haPri_1]; nlinarith
    · have hdrift : interconnectedDrift example20Plant example20Primary (φ t) (aPri t) =
          ![0, 1] := by
        rw [example20_drift_eq]; refine funext_fin2 ?_ ?_
        · simp only [evalPolyField_apply, example20DriftPoly_def, Matrix.cons_val_zero,
            Matrix.cons_val_one, evalStateAttack_add, evalStateAttack_neg, evalStateAttack_X_inl,
            evalStateAttack_X_inr, haPri_0, φ]; ring
        · simp only [evalPolyField_apply, example20DriftPoly_def, Matrix.cons_val_zero,
            Matrix.cons_val_one, evalStateAttack_add, evalStateAttack_sub, evalStateAttack_neg,
            evalStateAttack_mul, evalStateAttack_pow, evalStateAttack_X_inl,
            evalStateAttack_X_inr, haPri_1, φ]; ring
      rw [hdrift]; exact example20_printed_trajectory_deriv_pi φ rfl t
  have hadmSec : IsAdmissibleDrivenTrajectory
      (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
        example20Hs)
      (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly)
      φ aSec := by
    rw [isAdmissibleDrivenTrajectory_iff]
    refine ⟨hφ0, fun t ht ↦ ?_,
      fun T _ ↦ (isCompact_Icc.image haSec_cont).isBounded, fun t _ ↦ ?_⟩
    · rw [mem_polyAttackRelation_iff, example20PrintedAttackPoly_def]
      simp only [evalStateAttack_add, evalStateAttack_sub, evalStateAttack_one,
        evalStateAttack_pow, evalStateAttack_X_inr, haSec_0, haSec_1]
      have hp : 0 ≤ (31761 / 100000 : ℝ) * t ^ 3 + (6267 / 5000 : ℝ) * t := by positivity
      nlinarith
    · have hfield : secondaryClosedLoopField example20Plant example20Primary example20Cs
          example20Eu example20Hs (φ t) (aSec t) = ![0, 1] := by
        rw [secondaryClosedLoopField_def, example20_drift_eq, example20_inputMatrix_eq,
          example20_xs_eq]
        refine funext_fin2 ?_ ?_
        · simp only [Pi.add_apply, evalPolyField_apply, example20DriftPoly_def,
            example20InputMatrixPoly_def, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, evalPolyMatrix_apply, Matrix.of_apply, map_zero, zero_mul,
            add_zero, evalStateAttack_add, evalStateAttack_neg, evalStateAttack_X_inl,
            evalStateAttack_X_inr, haSec_0, φ]; ring
        · simp only [Pi.add_apply, evalPolyField_apply, example20DriftPoly_def,
            example20InputMatrixPoly_def, example20XsPoly_def, example20Hs_def,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, evalPolyMatrix_apply,
            Matrix.of_apply, map_one, one_mul, evalPolyVec_apply, MvPolynomial.eval_X, map_add,
            map_mul, map_pow, MvPolynomial.eval_C, evalStateAttack_add, evalStateAttack_sub,
            evalStateAttack_neg, evalStateAttack_mul, evalStateAttack_pow, evalStateAttack_X_inl,
            evalStateAttack_X_inr, haSec_1, φ]; ring
      rw [hfield]; exact example20_printed_trajectory_deriv_pi φ rfl t
  exact ⟨fun h ↦ example20_traj_two_not_mem_safe
      (by simpa [φ] using h φ aPri hadmPri 2 (by norm_num)),
    fun h ↦ example20_traj_two_not_mem_safe_relaxed
      (by simpa [φ] using h φ aPri hadmPri 2 (by norm_num)),
    fun h ↦ example20_traj_two_not_mem_safe (by simpa [φ] using h φ aSec hadmSec 2 (by norm_num)),
    fun h ↦ example20_traj_two_not_mem_safe_relaxed
      (by simpa [φ] using h φ aSec hadmSec 2 (by norm_num))⟩

/-- Reachable-set formulation of `example20_printed_attack_unsafe`. -/
theorem example20_printed_attack_reachable_not_subset :
    ¬ (reachableSet (interconnectedDrift example20Plant example20Primary)
          (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly) ⊆
        polySuperlevelSet example20SafePoly) ∧
      ¬ (reachableSet (interconnectedDrift example20Plant example20Primary)
          (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly) ⊆
        polySuperlevelSet (example20SafePoly + MvPolynomial.C (19 / 100))) ∧
      ¬ (reachableSet
          (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
            example20Hs)
          (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly) ⊆
        polySuperlevelSet example20SafePoly) ∧
      ¬ (reachableSet
          (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
            example20Hs)
          (polySuperlevelSet example20InitPoly) (polyAttackRelation example20PrintedAttackPoly) ⊆
        polySuperlevelSet (example20SafePoly + MvPolynomial.C (19 / 100))) := by
  simpa only [isSafeDrivenSystem_iff_reachableSet_subset] using example20_printed_attack_unsafe

end PrintedAttackCounterexample

/-! ### Primary controller relaxed SOS certificate (`V₁`, `γ = 0.19`) -/

section PrimaryRelaxedCertificate

/-- Candidate Lyapunov polynomial `V₁(x) = 0.67315 x₁² + 0.70356 x₂²` obtained for `γ = 0.19`. -/
noncomputable def example20V1 : MvPolynomial (Fin (2 + 0)) ℝ :=
  MvPolynomial.C (13463 / 20000) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (17589 / 25000) * MvPolynomial.X 1 ^ 2
theorem example20V1_def : example20V1 =
    MvPolynomial.C (13463 / 20000) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (17589 / 25000) * MvPolynomial.X 1 ^ 2 := by rfl

/-- The sublevel set `{x | V₁(x) ≤ 1}` extends outside the safe set `S = {x | s(x) ≥ 0}` at
`[6/5, 0]ᵀ`. -/
theorem example20_V1_not_subset_safe :
    ¬ (polySublevelOne example20V1 ⊆ polySuperlevelSet example20SafePoly) := by
  intro hsub
  have hmem : (![6 / 5, 0] : Fin (2 + 0) → ℝ) ∈ polySublevelOne example20V1 := by
    rw [mem_polySublevelOne_iff, example20V1_def]
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hsafe := hsub hmem
  rw [mem_polySuperlevelSet_iff, example20SafePoly_def] at hsafe
  simp only [map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hsafe; norm_num at hsafe

/-- First SOS multiplier `λ₁ = 1 / 0.67315` for `V₁`. -/
noncomputable def lam1_V1 : MvPolynomial (Fin (2 + 0)) ℝ := MvPolynomial.C (20000 / 13463)
theorem lam1_V1_def : lam1_V1 = MvPolynomial.C (20000 / 13463) := by rfl

/-- Second SOS multiplier `λ₂ = 1` for `V₁`. -/
noncomputable def lam2_V1 : MvPolynomial (Fin (2 + 0)) ℝ := 1
theorem lam2_V1_def : lam2_V1 = 1 := by rfl

/-- Third polynomial multiplier `λ₃` for `V₁` lifted into state-attack variables. -/
noncomputable def lam3_V1 : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ :=
  MvPolynomial.C (249 / 200) + MvPolynomial.C (-17 / 200) * MvPolynomial.X (Sum.inl 0) ^ 2 +
    MvPolynomial.C (-41 / 500) * MvPolynomial.X (Sum.inl 1) ^ 2 +
    MvPolynomial.C (-37 / 1000) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1)
theorem lam3_V1_def : lam3_V1 = MvPolynomial.C (249 / 200) +
    MvPolynomial.C (-17 / 200) * MvPolynomial.X (Sum.inl 0) ^ 2 +
    MvPolynomial.C (-41 / 500) * MvPolynomial.X (Sum.inl 1) ^ 2 +
    MvPolynomial.C (-37 / 1000) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) := by
  rfl

/-- Fourth SOS multiplier `λ₄ = 4 / 5` for `V₁`. -/
noncomputable def lam4_V1 : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ := MvPolynomial.C (4 / 5)
theorem lam4_V1_def : lam4_V1 = MvPolynomial.C (4 / 5) := by rfl

private lemma isSumSq_example20V1_lie :
    IsSumSq (-polyLieDeriv example20V1 example20DriftPoly -
      lam3_V1 * (liftStatePoly example20V1 - 1) - lam4_V1 * example20RepairedAttackPoly) := by
  let P := MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ
  let x1 : P := MvPolynomial.X (Sum.inl 0)
  let x2 : P := MvPolynomial.X (Sum.inl 1)
  let a1 : P := MvPolynomial.X (Sum.inr (Fin.castAdd 1 0))
  let a2 : P := MvPolynomial.X (Sum.inr (Fin.castAdd 1 1))
  let Q : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ :=
    3125 • (16000 * a1 - 13463 * x1) ^ 2 + 2000 • (20000 * a2 - 17589 * x2) ^ 2 +
    4447 • (10000 - 1709 * x1 ^ 2 - 15494 * x1 * x2 - 1934 * x2 ^ 2) ^ 2 +
    439 • (10000 * x1 ^ 2 - 23970 * x1 * x2 + 7581 * x2 ^ 2) ^ 2 +
    26475 • (2000 * x1 * x2 - 763 * x2 ^ 2) ^ 2 + 323646614 • (x2 ^ 2) ^ 2 +
    276070000 • (1 : MvPolynomial _ ℝ) ^ 2 + 770000 • (1 - x1 ^ 2) ^ 2 +
    18180000 • (1 + x1 * x2) ^ 2 + 4980000 • (1 + x2 ^ 2) ^ 2 + 235920713 • (x1 ^ 2) ^ 2 +
    71631962 • (x1 ^ 2 - x1 * x2) ^ 2 + 21158918 • (x1 ^ 2 + x2 ^ 2) ^ 2 +
    268253064 • (x1 * x2) ^ 2 + 65831782 • (x1 * x2 - x2 ^ 2) ^ 2 +
    5440 • (1250 * x1 - 389 * x2) ^ 2 + 1613971760 • x2 ^ 2 + 309796875 • x1 ^ 2 +
    4800000 • (x1 - x2) ^ 2
  have hQ : IsSumSq Q := by
    dsimp only [Q]; repeat first | exact isSumSq_nsmul_sq _ _ | apply IsSumSq.add
  refine isSumSq_of_pos_mul_eq 1000000000000 (by norm_num) ?_ hQ
  have hL : MvPolynomial.C (1000000000000 : ℝ) * polyLieDeriv example20V1 example20DriftPoly =
      1346300000000 * x1 * (-x1 + x2 + a1) + 1407120000000 * x2 * (-x2 - x1 ^ 2 * x2 + a2) := by
    rw [polyLieDeriv_def, Fin.sum_univ_two, example20V1_def, pderiv_diag_quad_0,
      pderiv_diag_quad_1, liftStatePoly_mul, liftStatePoly_mul, example20DriftPoly_def, mul_add]
    simp only [liftStatePoly_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      MvPolynomial.rename_C, MvPolynomial.rename_X, ← mul_assoc]
    rw [c_mul_c_eq 1000000000000 (2 * (13463 / 20000)) 1346300000000 (by norm_num),
      c_mul_c_eq 1000000000000 (2 * (17589 / 25000)) 1407120000000 (by norm_num)]
    simp only [map_ofNat]; ring
  have hM3 : MvPolynomial.C (1000000 : ℝ) * lam3_V1 =
      1245000 - 85000 * x1 ^ 2 - 82000 * x2 ^ 2 - 37000 * x1 * x2 := by
    rw [lam3_V1_def]; simp only [mul_add, ← mul_assoc]
    rw [c_mul_c_eq _ _ 1245000 (by norm_num), c_mul_c_eq _ _ (-85000) (by norm_num),
      c_mul_c_eq _ _ (-82000) (by norm_num), c_mul_c_eq _ _ (-37000) (by norm_num)]
    simp only [map_neg, map_ofNat]; ring
  have hV : MvPolynomial.C (1000000 : ℝ) * (liftStatePoly example20V1 - 1) =
      673150 * x1 ^ 2 + 703560 * x2 ^ 2 - 1000000 := by
    rw [example20V1_def, liftStatePoly_def]
    simp only [map_add, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
      mul_sub, mul_add, mul_one, ← mul_assoc]
    rw [c_mul_c_eq _ _ 673150 (by norm_num), c_mul_c_eq _ _ 703560 (by norm_num)]
    simp only [map_ofNat]; ring
  have hM4 : MvPolynomial.C (1000000000000 : ℝ) * (lam4_V1 * example20RepairedAttackPoly) =
      800000000000 * (1 - a1 ^ 2 - a2 ^ 2) := by
    rw [lam4_V1_def, example20RepairedAttackPoly_def, ← mul_assoc,
      c_mul_c_eq _ _ 800000000000 (by norm_num), map_ofNat]
  rw [mul_sub, mul_sub, mul_neg, hL,
    c_mul_prod_of_sq 1000000000000 1000000 (by norm_num), hM3, hV, hM4]
  dsimp only [Q]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Under the repaired attack constraint `1 - a₁² - a₂² ≥ 0`, `(V₁, λ₁, λ₂, λ₃, λ₄)` forms an
exact rational `IsPrimarySafetySOSCert` for `s + 0.19`, proving `R_a ⊆ {x | s(x) + 0.19 ≥ 0}` and
`IsSafeDrivenSystem` with respect to `{x | s(x) + 0.19 ≥ 0}`. -/
theorem example20_primary_relaxed_sosCert :
    IsPrimarySafetySOSCert (example20SafePoly + MvPolynomial.C (19 / 100))
        example20InitPoly example20V1 example20RepairedAttackPoly example20DriftPoly
        lam1_V1 lam2_V1 lam3_V1 lam4_V1 ∧
      reachableSet (interconnectedDrift example20Plant example20Primary)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20RepairedAttackPoly) ⊆
        polySuperlevelSet (example20SafePoly + MvPolynomial.C (19 / 100)) ∧
      IsSafeDrivenSystem (interconnectedDrift example20Plant example20Primary)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20RepairedAttackPoly)
        (polySuperlevelSet (example20SafePoly + MvPolynomial.C (19 / 100))) := by
  have hcert : IsPrimarySafetySOSCert (example20SafePoly + MvPolynomial.C (19 / 100))
      example20InitPoly example20V1 example20RepairedAttackPoly example20DriftPoly
      lam1_V1 lam2_V1 lam3_V1 lam4_V1 := by
    rw [isPrimarySafetySOSCert_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, isSumSq_example20V1_lie⟩
    · rw [lam1_V1_def]; exact isSumSq_const_nonneg (by norm_num)
    · rw [lam2_V1_def]; exact IsSumSq.one
    · rw [lam4_V1_def]; exact isSumSq_const_nonneg (by norm_num)
    · refine isSumSq_of_pos_mul_eq 1346300 (by norm_num) ?_
        ((isSumSq_nsmul_sq 60820 (MvPolynomial.X 1)).add
          (isSumSq_nsmul_sq 5987 (1 : MvPolynomial (Fin (2 + 0)) ℝ)))
      rw [example20SafePoly_def, example20V1_def, lam1_V1_def, mul_sub]
      simp only [mul_add, mul_sub, mul_one, ← mul_assoc]
      rw [c_mul_c_eq 1346300 (13 / 10) 1750190 (by norm_num),
        c_mul_c_eq 1346300 (19 / 100) 255797 (by norm_num),
        c_mul_c_eq 1346300 (20000 / 13463) 2000000 (by norm_num),
        c_mul_c_eq 2000000 (13463 / 20000) 1346300 (by norm_num),
        c_mul_c_eq 2000000 (17589 / 25000) 1407120 (by norm_num)]
      simp only [map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]; ring
    · refine isSumSq_of_pos_mul_eq 100000 (by norm_num) ?_
        ((isSumSq_nsmul_sq 32685 (MvPolynomial.X 0)).add
          ((isSumSq_nsmul_sq 29644 (MvPolynomial.X 1)).add
            (isSumSq_nsmul_sq 100000 (1 : MvPolynomial (Fin (2 + 0)) ℝ))))
      rw [example20V1_def, lam2_V1_def, example20InitPoly_def]
      simp only [one_mul, mul_sub, mul_add, mul_neg, mul_one, ← mul_assoc]
      rw [c_mul_c_eq 100000 _ 67315 (by norm_num), c_mul_c_eq 100000 _ 70356 (by norm_num)]
      simp only [map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]; ring
  exact ⟨hcert, primary_safety_of_sosCert example20Plant example20Primary
    (example20SafePoly + MvPolynomial.C (19 / 100)) example20InitPoly example20V1
    example20RepairedAttackPoly example20DriftPoly lam1_V1 lam2_V1 lam3_V1 lam4_V1
    example20_drift_eq hcert⟩

end PrimaryRelaxedCertificate

/-! ### Secondary synthesis and ellipsoidal SOS certificates (`h_s`, `V₂`, `P₂`) -/

section SecondaryCertificates

/-- Synthesized Lyapunov polynomial `V₂(x) = 0.8881 x₁² + 2.669 x₂²`. -/
noncomputable def example20V2 : MvPolynomial (Fin (2 + 0)) ℝ :=
  MvPolynomial.C (8881 / 10000) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (2669 / 1000) * MvPolynomial.X 1 ^ 2
theorem example20V2_def : example20V2 =
    MvPolynomial.C (8881 / 10000) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2669 / 1000) * MvPolynomial.X 1 ^ 2 := by rfl

/-- First SOS multiplier `λ₁ = 1 / 0.8881` for `V₂`. -/
noncomputable def lam1_V2 : MvPolynomial (Fin (2 + 0)) ℝ := MvPolynomial.C (10000 / 8881)
theorem lam1_V2_def : lam1_V2 = MvPolynomial.C (10000 / 8881) := by rfl

/-- Second SOS multiplier `λ₂ = 3` for `V₂`. -/
noncomputable def lam2_V2 : MvPolynomial (Fin (2 + 0)) ℝ := MvPolynomial.C 3
theorem lam2_V2_def : lam2_V2 = MvPolynomial.C 3 := by rfl

/-- Third polynomial multiplier `λ₃` for `V₂` lifted into state-attack variables. -/
noncomputable def lam3_V2 : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ :=
  MvPolynomial.C (1809 / 1250) + MvPolynomial.C (-3373 / 10000) * MvPolynomial.X (Sum.inl 0) ^ 2 +
    MvPolynomial.C (119 / 2000) * MvPolynomial.X (Sum.inl 1) ^ 2 +
    MvPolynomial.C (-79 / 5000) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1)
theorem lam3_V2_def : lam3_V2 = MvPolynomial.C (1809 / 1250) +
    MvPolynomial.C (-3373 / 10000) * MvPolynomial.X (Sum.inl 0) ^ 2 +
    MvPolynomial.C (119 / 2000) * MvPolynomial.X (Sum.inl 1) ^ 2 +
    MvPolynomial.C (-79 / 5000) * MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) := by
  rfl

/-- Fourth SOS multiplier `λ₄ = 1` for `V₂`. -/
noncomputable def lam4_V2 : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ := 1
theorem lam4_V2_def : lam4_V2 = 1 := by rfl

private lemma isSumSq_example20V2_lie :
    IsSumSq (-polyLieDeriv example20V2
        (secondaryClosedLoopPoly example20DriftPoly example20InputMatrixPoly example20XsPoly
          example20Hs) -
      lam3_V2 * (liftStatePoly example20V2 - 1) - lam4_V2 * example20RepairedAttackPoly) := by
  let P := MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ
  let x1 : P := MvPolynomial.X (Sum.inl 0)
  let x2 : P := MvPolynomial.X (Sum.inl 1)
  let a1 : P := MvPolynomial.X (Sum.inr (Fin.castAdd 1 0))
  let a2 : P := MvPolynomial.X (Sum.inr (Fin.castAdd 1 1))
  let Q : MvPolynomial (Fin (2 + 0) ⊕ Fin (2 + 1)) ℝ :=
    10000 • (10000 * a1 - 8881 * x1) ^ 2 + 1000000 • (1000 * a2 - 2669 * x2) ^ 2 +
    4469 • (10000 - 7330 * x1 ^ 2 - 16151 * x1 * x2 - 4898 * x2 ^ 2) ^ 2 +
    2364 • (5000 * x1 ^ 2 - 44164 * x1 * x2 + 1627 * x2 ^ 2) ^ 2 +
    482 • (10000 * x1 * x2 - 33657 * x2 ^ 2) ^ 2 + 876734328140 • (x2 ^ 2) ^ 2 +
    257510000 • (1 : MvPolynomial _ ℝ) ^ 2 + 22300000 • (1 - x1 ^ 2) ^ 2 +
    11810000 • (1 - x1 * x2) ^ 2 + 8380000 • (1 - x2 ^ 2) ^ 2 + 261800090 • (x1 ^ 2) ^ 2 +
    36273270 • (x1 ^ 2 - x1 * x2) ^ 2 + 21302540 • (x1 ^ 2 + x2 ^ 2) ^ 2 +
    763528847 • (x1 * x2) ^ 2 + 355202070 • (x1 * x2 - x2 ^ 2) ^ 2 +
    198 • (10000 * x1 - 87891 * x2) ^ 2 + 10119659562 • x2 ^ 2 +
    144250000 • x1 ^ 2 + 175820000 • (x1 - x2) ^ 2
  have hQ : IsSumSq Q := by
    dsimp only [Q]; repeat first | exact isSumSq_nsmul_sq _ _ | apply IsSumSq.add
  refine isSumSq_of_pos_mul_eq 1000000000000 (by norm_num) ?_ hQ
  have hf0 : MvPolynomial.C (1000000 : ℝ) * secondaryClosedLoopPoly example20DriftPoly
      example20InputMatrixPoly example20XsPoly example20Hs 0 = 1000000 * (-x1 + x2 + a1) := by
    rw [secondaryClosedLoopPoly_def]; dsimp only
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      example20DriftPoly_def, example20InputMatrixPoly_def]
    simp only [Matrix.cons_val_zero, Matrix.of_apply, liftStatePoly_def, map_zero, zero_mul,
      add_zero, map_ofNat]; rfl
  have hf1 : MvPolynomial.C (1000000 : ℝ) * secondaryClosedLoopPoly example20DriftPoly
      example20InputMatrixPoly example20XsPoly example20Hs 1 =
      1000000 * (-x2 - x1 ^ 2 * x2 + a2) - 317610 * x2 ^ 3 - 1253400 * x2 := by
    rw [secondaryClosedLoopPoly_def]; dsimp only
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      example20DriftPoly_def, example20InputMatrixPoly_def, example20XsPoly_def, example20Hs_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply, liftStatePoly_def,
      map_one, one_mul, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, MvPolynomial.rename_C,
      MvPolynomial.rename_X, mul_add, ← mul_assoc]
    rw [c_mul_c_eq _ _ (-317610) (by norm_num), c_mul_c_eq _ _ (-1253400) (by norm_num)]
    simp only [map_neg, map_ofNat]; ring
  have hp0 : MvPolynomial.C (1000000 : ℝ) * liftStatePoly (MvPolynomial.pderiv 0 example20V2) =
      1776200 * x1 := by
    rw [example20V2_def, pderiv_diag_quad_0, liftStatePoly_def, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_X, ← mul_assoc, c_mul_c_eq _ _ 1776200 (by norm_num), map_ofNat]
  have hp1 : MvPolynomial.C (1000000 : ℝ) * liftStatePoly (MvPolynomial.pderiv 1 example20V2) =
      5338000 * x2 := by
    rw [example20V2_def, pderiv_diag_quad_1, liftStatePoly_def, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_X, ← mul_assoc, c_mul_c_eq _ _ 5338000 (by norm_num), map_ofNat]
  have hL : MvPolynomial.C (1000000000000 : ℝ) * polyLieDeriv example20V2
      (secondaryClosedLoopPoly example20DriftPoly example20InputMatrixPoly example20XsPoly
        example20Hs) = (1776200 * x1) * (1000000 * (-x1 + x2 + a1)) +
      (5338000 * x2) * (1000000 * (-x2 - x1 ^ 2 * x2 + a2) - 317610 * x2 ^ 3 - 1253400 * x2) := by
    rw [polyLieDeriv_def, Fin.sum_univ_two, mul_add,
      c_mul_prod_of_sq 1000000000000 1000000 (by norm_num),
      c_mul_prod_of_sq 1000000000000 1000000 (by norm_num), hp0, hp1, hf0, hf1]
  have hM3 : MvPolynomial.C (1000000 : ℝ) * lam3_V2 =
      1447200 - 337300 * x1 ^ 2 + 59500 * x2 ^ 2 - 15800 * x1 * x2 := by
    rw [lam3_V2_def]; simp only [mul_add, ← mul_assoc]
    rw [c_mul_c_eq _ _ 1447200 (by norm_num), c_mul_c_eq _ _ (-337300) (by norm_num),
      c_mul_c_eq _ _ 59500 (by norm_num), c_mul_c_eq _ _ (-15800) (by norm_num)]
    simp only [map_neg, map_ofNat]; ring
  have hV : MvPolynomial.C (1000000 : ℝ) * (liftStatePoly example20V2 - 1) =
      888100 * x1 ^ 2 + 2669000 * x2 ^ 2 - 1000000 := by
    rw [example20V2_def, liftStatePoly_def]
    simp only [map_add, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
      mul_sub, mul_add, mul_one, ← mul_assoc]
    rw [c_mul_c_eq _ _ 888100 (by norm_num), c_mul_c_eq _ _ 2669000 (by norm_num)]
    simp only [map_ofNat]; ring
  have hM4 : MvPolynomial.C (1000000000000 : ℝ) * (lam4_V2 * example20RepairedAttackPoly) =
      1000000000000 * (1 - a1 ^ 2 - a2 ^ 2) := by
    rw [lam4_V2_def, one_mul, example20RepairedAttackPoly_def, map_ofNat]
  rw [mul_sub, mul_sub, mul_neg, hL,
    c_mul_prod_of_sq 1000000000000 1000000 (by norm_num), hM3, hV, hM4]
  dsimp only [Q]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Under the repaired attack constraint `1 - a₁² - a₂² ≥ 0`, `(h_s, V₂, λ₁, λ₂, λ₃, λ₄)` forms an
exact rational `IsSecondarySynthesisSOSCert` for `example20SafePoly`, proving `R̃_a ⊆ S`,
`IsSafeDrivenSystem` with respect to `S`, and `polySublevelOne example20V2 ⊆ S`. -/
theorem example20_secondary_sosCert :
    IsSecondarySynthesisSOSCert example20SafePoly example20InitPoly example20RepairedAttackPoly
        example20DriftPoly example20InputMatrixPoly example20XsPoly example20Hs example20V2
        lam1_V2 lam2_V2 lam3_V2 lam4_V2 ∧
      reachableSet
        (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
          example20Hs)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20RepairedAttackPoly) ⊆
        polySuperlevelSet example20SafePoly ∧
      IsSafeDrivenSystem
        (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
          example20Hs)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20RepairedAttackPoly)
        (polySuperlevelSet example20SafePoly) ∧
      polySublevelOne example20V2 ⊆ polySuperlevelSet example20SafePoly := by
  have hcert : IsSecondarySynthesisSOSCert example20SafePoly example20InitPoly
      example20RepairedAttackPoly example20DriftPoly example20InputMatrixPoly example20XsPoly
      example20Hs example20V2 lam1_V2 lam2_V2 lam3_V2 lam4_V2 := by
    rw [isSecondarySynthesisSOSCert_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, isSumSq_example20V2_lie⟩
    · rw [lam1_V2_def]; exact isSumSq_const_nonneg (by norm_num)
    · rw [lam2_V2_def]; exact isSumSq_const_nonneg (by norm_num)
    · rw [lam4_V2_def]; exact IsSumSq.one
    · refine isSumSq_of_pos_mul_eq 88810 (by norm_num) ?_
        ((isSumSq_nsmul_sq 178090 (MvPolynomial.X 1)).add
          (isSumSq_nsmul_sq 15453 (1 : MvPolynomial (Fin (2 + 0)) ℝ)))
      rw [example20SafePoly_def, example20V2_def, lam1_V2_def, mul_sub]
      simp only [mul_add, mul_sub, mul_one, ← mul_assoc]
      rw [c_mul_c_eq 88810 (13 / 10) 115453 (by norm_num),
        c_mul_c_eq 88810 (10000 / 8881) 100000 (by norm_num),
        c_mul_c_eq 100000 (8881 / 10000) 88810 (by norm_num),
        c_mul_c_eq 100000 (2669 / 1000) 266900 (by norm_num)]
      simp only [map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]; ring
    · refine isSumSq_of_pos_mul_eq 10000 (by norm_num) ?_
        ((isSumSq_nsmul_sq 21119 (MvPolynomial.X 0)).add
          ((isSumSq_nsmul_sq 3310 (MvPolynomial.X 1)).add
            (isSumSq_nsmul_sq 10000 (1 : MvPolynomial (Fin (2 + 0)) ℝ))))
      rw [example20V2_def, lam2_V2_def, example20InitPoly_def]
      simp only [mul_sub, mul_add, mul_neg, mul_one, ← mul_assoc]
      rw [c_mul_c_eq 10000 _ 8881 (by norm_num), c_mul_c_eq 10000 _ 26690 (by norm_num),
        c_mul_c_eq 10000 3 30000 (by norm_num)]
      simp only [map_ofNat, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hsafe := secondary_safety_of_sosCert example20Plant example20Primary example20Cs
    example20Eu example20_drift_eq example20_inputMatrix_eq example20_xs_eq hcert
  exact ⟨hcert, hsafe.1, hsafe.2, (secondary_sublevel_containment_of_sosCert hcert).2⟩

/-- Ellipsoid matrix `P₂ = diag(0.8881, 2.669)` matching `example20V2`. -/
noncomputable def example20P2 : Matrix (Fin (2 + 0)) (Fin (2 + 0)) ℝ :=
  Matrix.of ![![8881 / 10000, 0], ![0, 2669 / 1000]]
theorem example20P2_def :
    example20P2 = Matrix.of ![![8881 / 10000, 0], ![0, 2669 / 1000]] := by rfl

/-- `example20P2 = diag(0.8881, 2.669)` is positive definite and satisfies the repaired
ellipsoidal synthesis certificate with `λ₅ = 1`, enclosing `polySublevelOne example20V2` and the
closed-loop reachable set inside `ellipsoidSet example20P2`. -/
theorem example20_secondary_ellipsoidCert :
    example20P2.PosDef ∧
      IsRepairedEllipsoidSynthesisSOSCert example20P2 example20SafePoly example20InitPoly
        example20RepairedAttackPoly example20DriftPoly example20InputMatrixPoly example20XsPoly
        example20Hs example20V2 lam1_V2 lam2_V2 lam3_V2 lam4_V2 1 ∧
      polySublevelOne example20V2 ⊆ ellipsoidSet example20P2 ∧
      reachableSet
        (secondaryClosedLoopField example20Plant example20Primary example20Cs example20Eu
          example20Hs)
        (polySuperlevelSet example20InitPoly) (polyAttackRelation example20RepairedAttackPoly) ⊆
        ellipsoidSet example20P2 := by
  have hP2_posDef : example20P2.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [example20P2_def], fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ example20P2 *ᵥ x =
        (8881 / 10000 : ℝ) * x 0 ^ 2 + (2669 / 1000 : ℝ) * x 1 ^ 2 := by
      simp only [star_trivial, example20P2_def, dotProduct, Matrix.mulVec, Matrix.of_apply]
      rw [sum_fin_two_zero, sum_fin_two_zero, sum_fin_two_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hquad]
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero (fun h1 ↦ hx (funext_fin2 h0 h1))
      nlinarith [sq_nonneg (x 0)]
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 1)]
  have hquad : quadFormPoly example20P2 = example20V2 := by
    rw [quadFormPoly_def, example20V2_def, example20P2_def, sum_fin_two_zero, sum_fin_two_zero,
      sum_fin_two_zero]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul]
    ring
  have hcert : IsRepairedEllipsoidSynthesisSOSCert example20P2 example20SafePoly example20InitPoly
      example20RepairedAttackPoly example20DriftPoly example20InputMatrixPoly example20XsPoly
      example20Hs example20V2 lam1_V2 lam2_V2 lam3_V2 lam4_V2 1 := by
    rw [isRepairedEllipsoidSynthesisSOSCert_iff]
    refine ⟨example20_secondary_sosCert.1, IsSumSq.one, ?_⟩
    rw [hquad, one_mul, sub_self]; exact IsSumSq.zero
  have hsafety := repaired_ellipsoid_synthesis_safety example20Plant example20Primary example20Cs
    example20Eu example20P2 example20_drift_eq example20_inputMatrix_eq example20_xs_eq hcert
  exact ⟨hP2_posDef, hcert, hsafety.1, hsafety.2.1⟩

end SecondaryCertificates

end Papers.arxiv_2304_10359
