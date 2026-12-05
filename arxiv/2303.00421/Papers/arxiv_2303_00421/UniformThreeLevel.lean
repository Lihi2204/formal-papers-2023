module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. N. Vabishchevich, "Operator-difference
   schemes on non-uniform grids for second-order evolutionary equations", arXiv:2303.00421 (v1),
   https://arxiv.org/abs/2303.00421v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_00421.EnergyNorms

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy Problem and Uniform Three-Level Schemes for Second-Order Evolutionary Equations

Formalization of the Cauchy problem for second-order linear evolutionary equations
`C u'' + B u' + A u = f` in a real Hilbert space, its continuous energy a priori estimate, and
unconditional stability and unique solvability of weighted three-level operator-difference schemes
on uniform time grids, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_00421.IsSecondOrderEvolutionSol`: solution predicate for the continuous
  second-order Cauchy problem on `[0, ∞)`, with `_def` and `@[simp, grind =] _iff` lemmas.
- `Papers.arxiv_2303_00421.secondOrder_energy_deriv`: time derivative of the total `(C, A)`
  energy along solutions.
- `Papers.arxiv_2303_00421.secondOrder_rhs_bound`: quadratic Young bound on the forcing inner
  product in the `B`- and `B⁻¹`-energy norms.
- `Papers.arxiv_2303_00421.secondOrder_apriori_estimate`: continuous energy a priori stability
  estimate for solutions of the second-order Cauchy problem.
- `Papers.arxiv_2303_00421.IsUniformThreeLevelSol`: solution predicate for the weighted
  three-level operator-difference scheme on a uniform time grid, with `_def` and `_iff` lemmas.
- `Papers.arxiv_2303_00421.uniformThreeLevel_shifted_eq`,
  `Papers.arxiv_2303_00421.uniformThreeLevel_diff_eq`,
  `Papers.arxiv_2303_00421.uniformThreeLevel_step_estimate`,
  `Papers.arxiv_2303_00421.uniformThreeLevel_stability`: shifted-operator and difference
  reformulations, one-step energy inequality, and global unconditional stability for `σ ≥ 1 / 4`.
- `Papers.arxiv_2303_00421.existsUnique_uniformThreeLevelSol`: existence and uniqueness of the
  three-level discrete solution for `σ ≥ 0` and `τ > 0`.

## Source correspondence

- `nonunifrm.tex` (`arXiv:2303.00421v1`, Section 2,
  Eqs. `\eqref{2.1}`--`\eqref{2.10}`, Theorem `\ref{t-1}`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_2303_00421

section ContinuousProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the second-order Cauchy problem `C u'' + B u' + A u = f` on `[0, ∞)`
with initial conditions `u 0 = u0` and `u' 0 = u'0`. -/
def IsSecondOrderEvolutionSol (C B A : H →L[ℝ] H) (f u u' u'' : ℝ → H) (u0 u'0 : H) : Prop :=
  u 0 = u0 ∧ u' 0 = u'0 ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u' (u'' t) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), C (u'' t) + B (u' t) + A (u t) = f t)

/-- Definitional characterization of `IsSecondOrderEvolutionSol`. -/
theorem isSecondOrderEvolutionSol_def (C B A : H →L[ℝ] H) (f u u' u'' : ℝ → H) (u0 u'0 : H) :
    IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0 ↔
      u 0 = u0 ∧ u' 0 = u'0 ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u' (u'' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), C (u'' t) + B (u' t) + A (u t) = f t) :=
  Iff.rfl

/-- Simplification characterization of `IsSecondOrderEvolutionSol`. -/
@[simp, grind =]
theorem isSecondOrderEvolutionSol_iff (C B A : H →L[ℝ] H) (f u u' u'' : ℝ → H) (u0 u'0 : H) :
    IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0 ↔
      u 0 = u0 ∧ u' 0 = u'0 ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u' (u'' t) (Set.Ici 0) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), C (u'' t) + B (u' t) + A (u t) = f t) :=
  Iff.rfl

variable [CompleteSpace H]

/-- Time derivative of the total energy `(1 / 2) * (‖u' s‖_C ^ 2 + ‖u s‖_A ^ 2)` along a
solution of the second-order evolutionary equation for self-adjoint positive operators
`C, A, B`. -/
theorem secondOrder_energy_deriv {C B A : H →L[ℝ] H}
    (hC_sa : IsSelfAdjoint C) (hC_pos : 0 ≤ C)
    (hA_sa : IsSelfAdjoint A) (hA_pos : 0 ≤ A)
    (hB_sa : IsSelfAdjoint B) (hB_pos : 0 ≤ B)
    {f u u' u'' : ℝ → H} {u0 u'0 : H}
    (hsol : IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * (C.deformedNorm (u' s) ^ 2 + A.deformedNorm (u s) ^ 2))
      (⟪f t, u' t⟫_ℝ - B.deformedNorm (u' t) ^ 2) (Set.Ici 0) t := by
  have hdC : HasDerivWithinAt (fun s ↦ C.deformedNorm (u' s) ^ 2)
      (2 * ⟪C (u' t), u'' t⟫_ℝ) (Set.Ici 0) t :=
    hasDerivWithinAt_deformedNorm_sq hC_sa hC_pos (hsol.2.2.2.1 t ht)
  have hdA : HasDerivWithinAt (fun s ↦ A.deformedNorm (u s) ^ 2)
      (2 * ⟪A (u t), u' t⟫_ℝ) (Set.Ici 0) t :=
    hasDerivWithinAt_deformedNorm_sq hA_sa hA_pos (hsol.2.2.1 t ht)
  have hdsum : HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * (C.deformedNorm (u' s) ^ 2 + A.deformedNorm (u s) ^ 2))
      (0 * (C.deformedNorm (u' t) ^ 2 + A.deformedNorm (u t) ^ 2) +
        (1 / 2 : ℝ) * (2 * ⟪C (u' t), u'' t⟫_ℝ + 2 * ⟪A (u t), u' t⟫_ℝ)) (Set.Ici 0) t :=
    HasDerivWithinAt.mul (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (1 / 2 : ℝ)) (hdC.add hdA)
  have hC_comm : ⟪C (u' t), u'' t⟫_ℝ = ⟪C (u'' t), u' t⟫_ℝ := by
    rw [inner_selfAdjoint_comm hC_sa (u' t) (u'' t), real_inner_comm]
  have hB_sq : B.deformedNorm (u' t) ^ 2 = ⟪B (u' t), u' t⟫_ℝ := by
    rw [deformedNorm_sq_eq_inner hB_pos (u' t), inner_selfAdjoint_comm hB_sa, real_inner_comm]
  have heq : 0 * (C.deformedNorm (u' t) ^ 2 + A.deformedNorm (u t) ^ 2) +
      (1 / 2 : ℝ) * (2 * ⟪C (u' t), u'' t⟫_ℝ + 2 * ⟪A (u t), u' t⟫_ℝ) =
      ⟪f t, u' t⟫_ℝ - B.deformedNorm (u' t) ^ 2 := by
    rw [← hsol.2.2.2.2 t ht, inner_add_left, inner_add_left, hC_comm, hB_sq]
    ring
  rwa [heq] at hdsum

/-- Dual Young upper bound `⟪f, w⟫_ℝ ≤ ‖w‖_B ^ 2 + (1 / 4) * ‖f‖_{B⁻¹} ^ 2` for a strictly
positive operator `B`. -/
theorem secondOrder_rhs_bound {B : H →L[ℝ] H} (hB : IsStrictlyPositive B) (f w : H) :
    ⟪f, w⟫_ℝ ≤ B.deformedNorm w ^ 2 + (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm f ^ 2 := by
  have hyoung := inner_le_young_deformedNorm hB (by norm_num : (0 : ℝ) < 1) f w
  have h1 : (1 : ℝ) * B.deformedNorm w ^ 2 = B.deformedNorm w ^ 2 := one_mul _
  have h4 : ((4 : ℝ) * 1)⁻¹ = (1 / 4 : ℝ) := by norm_num
  rwa [h1, h4] at hyoung

/-- Continuous energy a priori stability estimate for solutions of the second-order Cauchy
problem with self-adjoint uniformly coercive operators `A, B, C`. -/
theorem secondOrder_apriori_estimate {C B A : H →L[ℝ] H}
    (hA_sa : IsSelfAdjoint A) {νA : ℝ} (hνA : 0 < νA)
    (hA : ∀ x : H, νA * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hB_sa : IsSelfAdjoint B) {νB : ℝ} (hνB : 0 < νB)
    (hB : ∀ x : H, νB * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ)
    (hC_sa : IsSelfAdjoint C) {νC : ℝ} (hνC : 0 < νC)
    (hC : ∀ x : H, νC * ‖x‖ ^ 2 ≤ ⟪C x, x⟫_ℝ)
    {f u u' u'' : ℝ → H} {u0 u'0 : H}
    (hsol : IsSecondOrderEvolutionSol C B A f u u' u'' u0 u'0)
    (hf : ContinuousOn f (Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    C.deformedNorm (u' t) ^ 2 + A.deformedNorm (u t) ^ 2 ≤
      C.deformedNorm u'0 ^ 2 + A.deformedNorm u0 ^ 2 +
        (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f θ) ^ 2 := by
  have hA_pos : 0 ≤ A := nonneg_of_coercive hA_sa hνA hA
  have hB_sp : IsStrictlyPositive B := isStrictlyPositive_of_coercive hB_sa hνB hB
  have hB_pos : 0 ≤ B := hB_sp.nonneg
  have hC_sp : IsStrictlyPositive C := isStrictlyPositive_of_coercive hC_sa hνC hC
  have hC_pos : 0 ≤ C := hC_sp.nonneg
  have hB_inv_pos : 0 ≤ Ring.inverse B := hB_sp.ringInverse.nonneg
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (C.deformedNorm (u' s) ^ 2 + A.deformedNorm (u s) ^ 2)
  let E' : ℝ → ℝ := fun s ↦ ⟪f s, u' s⟫_ℝ - B.deformedNorm (u' s) ^ 2
  let G : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * (Ring.inverse B).deformedNorm (f s) ^ 2
  have hderiv_ici : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt E (E' s) (Set.Ici 0) s :=
    fun s hs ↦ secondOrder_energy_deriv hC_sa hC_pos hA_sa hA_pos hB_sa hB_pos hsol hs
  have hcont_E_ici : ContinuousOn E (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ (hderiv_ici s hs).continuousWithinAt
  have hcont_E : ContinuousOn E (Set.Icc 0 t) := hcont_E_ici.mono fun _ hx ↦ hx.1
  have hderiv_ioo : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E (E' s) s :=
    fun s hs ↦ (hderiv_ici s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hcont_u : ContinuousOn u (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ (hsol.2.2.1 s hs).continuousWithinAt
  have hcont_u' : ContinuousOn u' (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ (hsol.2.2.2.1 s hs).continuousWithinAt
  have hu'' : ContinuousOn u'' (Set.Ici (0 : ℝ)) := by
    have hcont_rhs : ContinuousOn (fun s ↦ Ring.inverse C (f s - B (u' s) - A (u s)))
        (Set.Ici (0 : ℝ)) :=
      (Ring.inverse C).continuous.comp_continuousOn
        ((hf.sub (B.continuous.comp_continuousOn hcont_u')).sub
          (A.continuous.comp_continuousOn hcont_u))
    refine hcont_rhs.congr fun s hs ↦ ?_
    have hCeq : C (u'' s) = f s - B (u' s) - A (u s) := by
      rw [← hsol.2.2.2.2 s hs]
      abel
    calc u'' s = Ring.inverse C (C (u'' s)) := (ringInverse_apply_self hC_sp (u'' s)).symm
      _ = Ring.inverse C (f s - B (u' s) - A (u s)) := by rw [hCeq]
  have hcont_E' : ContinuousOn E' (Set.Icc 0 t) := by
    have h1 : ContinuousOn (fun s ↦ ⟪C (u'' s) + A (u s), u' s⟫_ℝ) (Set.Ici (0 : ℝ)) :=
      ((C.continuous.comp_continuousOn hu'').add (A.continuous.comp_continuousOn hcont_u)).inner
        hcont_u'
    refine (h1.congr fun s hs ↦ ?_).mono fun _ hx ↦ hx.1
    dsimp only [E']
    rw [← hsol.2.2.2.2 s hs, inner_add_left, inner_add_left, inner_add_left,
      deformedNorm_sq_eq_inner hB_pos (u' s)]
    ring
  have hcont_G : ContinuousOn G (Set.Icc 0 t) := by
    have h1 : ContinuousOn (fun s ↦ (1 / 4 : ℝ) * ⟪Ring.inverse B (f s), f s⟫_ℝ)
        (Set.Ici (0 : ℝ)) :=
      (((Ring.inverse B).continuous.comp_continuousOn hf).inner hf).const_mul (1 / 4 : ℝ)
    refine (h1.congr fun s _ ↦ ?_).mono fun _ hx ↦ hx.1
    simp only [G, deformedNorm_sq_eq_inner hB_inv_pos]
  have hint_E' : IntervalIntegrable E' volume 0 t := hcont_E'.intervalIntegrable_of_Icc ht
  have hint_G : IntervalIntegrable G volume 0 t := hcont_G.intervalIntegrable_of_Icc ht
  have hftc : ∫ θ in (0 : ℝ)..t, E' θ = E t - E 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_E hderiv_ioo hint_E'
  have hle_pt : ∀ s ∈ Set.Icc 0 t, E' s ≤ G s := fun s _ ↦ by
    have hbound := secondOrder_rhs_bound hB_sp (f s) (u' s)
    dsimp only [E', G]
    linarith
  have hint_le : ∫ θ in (0 : ℝ)..t, E' θ ≤ ∫ θ in (0 : ℝ)..t, G θ :=
    intervalIntegral.integral_mono_on ht hint_E' hint_G hle_pt
  have hint_mul : ∫ θ in (0 : ℝ)..t, G θ =
      (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..t, (Ring.inverse B).deformedNorm (f θ) ^ 2 :=
    intervalIntegral.integral_const_mul (1 / 4 : ℝ) _
  rw [hint_mul] at hint_le
  dsimp only [E] at hftc
  rw [hsol.1, hsol.2.1] at hftc
  linarith

end ContinuousProblem

section UniformThreeLevelScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the weighted three-level operator-difference scheme on a uniform time
grid with step `τ` and weight `σ`, starting from `y 0 = u0` and `y 1 = u1Til`. -/
def IsUniformThreeLevelSol (C B A : H →L[ℝ] H) (τ σ : ℝ) (u0 u1Til : H)
    (f y : ℕ → H) : Prop :=
  y 0 = u0 ∧ y 1 = u1Til ∧ ∀ n : ℕ, 1 ≤ n →
    C ((τ ^ 2)⁻¹ • (y (n + 1) - (2 : ℝ) • y n + y (n - 1))) +
      B ((2 * τ)⁻¹ • (y (n + 1) - y (n - 1))) +
      A (threeLevelWeight σ (y (n - 1)) (y n) (y (n + 1))) = f n

/-- Definitional characterization of `IsUniformThreeLevelSol`. -/
theorem isUniformThreeLevelSol_def (C B A : H →L[ℝ] H) (τ σ : ℝ) (u0 u1Til : H)
    (f y : ℕ → H) :
    IsUniformThreeLevelSol C B A τ σ u0 u1Til f y ↔
      y 0 = u0 ∧ y 1 = u1Til ∧ ∀ n : ℕ, 1 ≤ n →
        C ((τ ^ 2)⁻¹ • (y (n + 1) - (2 : ℝ) • y n + y (n - 1))) +
          B ((2 * τ)⁻¹ • (y (n + 1) - y (n - 1))) +
          A (threeLevelWeight σ (y (n - 1)) (y n) (y (n + 1))) = f n :=
  Iff.rfl

/-- Simplification characterization of `IsUniformThreeLevelSol`. -/
@[simp, grind =]
theorem isUniformThreeLevelSol_iff (C B A : H →L[ℝ] H) (τ σ : ℝ) (u0 u1Til : H)
    (f y : ℕ → H) :
    IsUniformThreeLevelSol C B A τ σ u0 u1Til f y ↔
      y 0 = u0 ∧ y 1 = u1Til ∧ ∀ n : ℕ, 1 ≤ n →
        C ((τ ^ 2)⁻¹ • (y (n + 1) - (2 : ℝ) • y n + y (n - 1))) +
          B ((2 * τ)⁻¹ • (y (n + 1) - y (n - 1))) +
          A (threeLevelWeight σ (y (n - 1)) (y n) (y (n + 1))) = f n :=
  Iff.rfl

/-- Shifted-operator reformulation of the uniform three-level scheme using
`D = shiftedThreeLevelOp C A τ σ` for nonzero time step `τ`. -/
theorem uniformThreeLevel_shifted_eq {C B A : H →L[ℝ] H} {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    {u0 u1Til : H} {f y : ℕ → H}
    (hsol : IsUniformThreeLevelSol C B A τ σ u0 u1Til f y)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedThreeLevelOp C A τ σ ((τ ^ 2)⁻¹ • (y (n + 1) - (2 : ℝ) • y n + y (n - 1))) +
      B ((2 * τ)⁻¹ • (y (n + 1) - y (n - 1))) +
      (1 / 4 : ℝ) • A (y (n + 1) + (2 : ℝ) • y n + y (n - 1)) = f n := by
  have heq := hsol.2.2 n hn
  have hA1 : A (threeLevelWeight σ (y (n - 1)) (y n) (y (n + 1))) =
      (1 / 4 : ℝ) • A (y (n + 1) + (2 : ℝ) • y n + y (n - 1)) +
        (σ - 1 / 4) • A (y (n + 1) - (2 : ℝ) • y n + y (n - 1)) := by
    rw [threeLevelWeight_eq_quarter_add, map_add, map_smul, map_smul]
  rw [hA1] at heq
  simp only [shiftedThreeLevelOp_apply]
  have hcoeff : ((σ - 1 / 4) * τ ^ 2) • A ((τ ^ 2)⁻¹ • (y (n + 1) - (2 : ℝ) • y n + y (n - 1))) =
      (σ - 1 / 4) • A (y (n + 1) - (2 : ℝ) • y n + y (n - 1)) := by
    rw [map_smul, smul_smul]
    congr 1
    field_simp [hτ]
  rw [hcoeff, ← heq]
  abel

/-- First-difference and midpoint-average reformulation of the uniform three-level scheme for
nonzero time step `τ`. -/
theorem uniformThreeLevel_diff_eq {C B A : H →L[ℝ] H} {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ)
    {u0 u1Til : H} {f y : ℕ → H}
    (hsol : IsUniformThreeLevelSol C B A τ σ u0 u1Til f y)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedThreeLevelOp C A τ σ ((τ ^ 2)⁻¹ • ((y (n + 1) - y n) - (y n - y (n - 1)))) +
      B ((2 * τ)⁻¹ • ((y (n + 1) - y n) + (y n - y (n - 1)))) +
      A ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (y (n + 1) + y n) +
        (1 / 2 : ℝ) • (y n + y (n - 1)))) = f n := by
  have hshift := uniformThreeLevel_shifted_eq hτ σ hsol hn
  have hs_sub : (y (n + 1) - y n) - (y n - y (n - 1)) =
      y (n + 1) - (2 : ℝ) • y n + y (n - 1) := by
    module
  have hs_add : (y (n + 1) - y n) + (y n - y (n - 1)) = y (n + 1) - y (n - 1) := by
    module
  have hr_add : A ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (y (n + 1) + y n) +
      (1 / 2 : ℝ) • (y n + y (n - 1)))) =
      (1 / 4 : ℝ) • A (y (n + 1) + (2 : ℝ) • y n + y (n - 1)) := by
    have hvec : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (y (n + 1) + y n) +
        (1 / 2 : ℝ) • (y n + y (n - 1))) =
        (1 / 4 : ℝ) • (y (n + 1) + (2 : ℝ) • y n + y (n - 1)) := by
      module
    rw [hvec, map_smul]
  rw [hs_sub, hs_add, hr_add]
  exact hshift

variable [CompleteSpace H]

private lemma shiftedThreeLevelOp_nonneg {C A : H →L[ℝ] H}
    (hC_sa : IsSelfAdjoint C) (hC_pos : 0 ≤ C)
    (hA_sa : IsSelfAdjoint A) (hA_pos : 0 ≤ A)
    (τ : ℝ) {σ : ℝ} (hσ : 1 / 4 ≤ σ) :
    0 ≤ shiftedThreeLevelOp C A τ σ := by
  have hD_sa : IsSelfAdjoint (shiftedThreeLevelOp C A τ σ) :=
    isSelfAdjoint_shiftedThreeLevelOp hC_sa hA_sa τ σ
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨hD_sa.isSymmetric, fun x ↦ ?_⟩
  simp only [shiftedThreeLevelOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hCx : 0 ≤ ⟪C x, x⟫_ℝ := by
    simpa [RCLike.re_to_real, real_inner_comm] using
      ContinuousLinearMap.re_deformedInner_self_nonneg hC_pos x
  have hAx : 0 ≤ ⟪A x, x⟫_ℝ := by
    simpa [RCLike.re_to_real, real_inner_comm] using
      ContinuousLinearMap.re_deformedInner_self_nonneg hA_pos x
  have hcoeff : 0 ≤ (σ - 1 / 4) * τ ^ 2 := mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg τ)
  nlinarith

/-- One-step energy inequality for the uniform three-level scheme when `1 / 4 ≤ σ` and `0 < τ`. -/
theorem uniformThreeLevel_step_estimate {C B A : H →L[ℝ] H}
    (hC_sa : IsSelfAdjoint C) (hC_pos : 0 ≤ C)
    (hB : IsStrictlyPositive B)
    (hA_sa : IsSelfAdjoint A) (hA_pos : 0 ≤ A)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 4 ≤ σ)
    {u0 u1Til : H} {f y : ℕ → H}
    (hsol : IsUniformThreeLevelSol C B A τ σ u0 u1Til f y)
    {n : ℕ} (hn : 1 ≤ n) :
    (shiftedThreeLevelOp C A τ σ).deformedNorm (τ⁻¹ • (y (n + 1) - y n)) ^ 2 +
      A.deformedNorm ((1 / 2 : ℝ) • (y (n + 1) + y n)) ^ 2 ≤
      (shiftedThreeLevelOp C A τ σ).deformedNorm (τ⁻¹ • (y n - y (n - 1))) ^ 2 +
        A.deformedNorm ((1 / 2 : ℝ) • (y n + y (n - 1))) ^ 2 +
        (1 / 2 : ℝ) * τ * (Ring.inverse B).deformedNorm (f n) ^ 2 := by
  set D := shiftedThreeLevelOp C A τ σ
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_shiftedThreeLevelOp hC_sa hA_sa τ σ
  have hD_pos : 0 ≤ D := shiftedThreeLevelOp_nonneg hC_sa hC_pos hA_sa hA_pos τ hσ
  set s1 : H := y (n + 1) - y n
  set s0 : H := y n - y (n - 1)
  set r1 : H := (1 / 2 : ℝ) • (y (n + 1) + y n)
  set r0 : H := (1 / 2 : ℝ) • (y n + y (n - 1))
  have heq := uniformThreeLevel_diff_eq hτ.ne' σ hsol hn
  have hinner : ⟪D ((τ ^ 2)⁻¹ • (s1 - s0)) + B ((2 * τ)⁻¹ • (s1 + s0)) +
      A ((1 / 2 : ℝ) • (r1 + r0)), s1 + s0⟫_ℝ = ⟪f n, s1 + s0⟫_ℝ := by
    rw [heq]
  have hD_term : ⟪D ((τ ^ 2)⁻¹ • (s1 - s0)), s1 + s0⟫_ℝ =
      D.deformedNorm (τ⁻¹ • s1) ^ 2 - D.deformedNorm (τ⁻¹ • s0) ^ 2 := by
    have h1 : (τ ^ 2)⁻¹ • (s1 - s0) = τ⁻¹ • (τ⁻¹ • s1 - τ⁻¹ • s0) := by
      rw [sq, mul_inv, mul_smul, smul_sub]
    have h2 : s1 + s0 = τ • (τ⁻¹ • s1 + τ⁻¹ • s0) := by
      rw [← one_smul ℝ (s1 + s0), ← mul_inv_cancel₀ hτ.ne', mul_smul, smul_add]
    rw [h1, h2, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
    exact inner_sub_add_eq_deformedNorm_sq_sub hD_sa hD_pos (τ⁻¹ • s1) (τ⁻¹ • s0)
  have hB_term : ⟪B ((2 * τ)⁻¹ • (s1 + s0)), s1 + s0⟫_ℝ =
      (2 * τ)⁻¹ * B.deformedNorm (s1 + s0) ^ 2 := by
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, deformedNorm_sq_eq_inner hB.nonneg]
  have hA_term : ⟪A ((1 / 2 : ℝ) • (r1 + r0)), s1 + s0⟫_ℝ =
      A.deformedNorm r1 ^ 2 - A.deformedNorm r0 ^ 2 := by
    have hs_eq : s1 + s0 = (2 : ℝ) • (r1 - r0) := by
      simp only [s1, s0, r1, r0]
      module
    rw [hs_eq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← mul_assoc, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_mul]
    exact inner_add_sub_eq_deformedNorm_sq_sub hA_sa hA_pos r1 r0
  have hyoung := inner_le_young_deformedNorm hB (by positivity : 0 < (2 * τ)⁻¹) (f n) (s1 + s0)
  have hcoeff : (4 * (2 * τ)⁻¹)⁻¹ = (1 / 2 : ℝ) * τ := by
    field_simp [hτ.ne']
    ring
  rw [inner_add_left, inner_add_left, hD_term, hB_term, hA_term] at hinner
  rw [hcoeff] at hyoung
  linarith

/-- Unconditional stability estimate for the uniform three-level scheme with `1 / 4 ≤ σ` and
`0 < τ` for self-adjoint uniformly coercive operators `A, B, C`. -/
theorem uniformThreeLevel_stability {C B A : H →L[ℝ] H}
    (hA_sa : IsSelfAdjoint A) {νA : ℝ} (hνA : 0 < νA)
    (hA : ∀ x : H, νA * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hB_sa : IsSelfAdjoint B) {νB : ℝ} (hνB : 0 < νB)
    (hB : ∀ x : H, νB * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ)
    (hC_sa : IsSelfAdjoint C) {νC : ℝ} (hνC : 0 < νC)
    (hC : ∀ x : H, νC * ‖x‖ ^ 2 ≤ ⟪C x, x⟫_ℝ)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 4 ≤ σ)
    {u0 u1Til : H} {f y : ℕ → H}
    (hsol : IsUniformThreeLevelSol C B A τ σ u0 u1Til f y) (n : ℕ) :
    (shiftedThreeLevelOp C A τ σ).deformedNorm (τ⁻¹ • (y (n + 1) - y n)) ^ 2 +
      A.deformedNorm ((1 / 2 : ℝ) • (y (n + 1) + y n)) ^ 2 ≤
      (shiftedThreeLevelOp C A τ σ).deformedNorm (τ⁻¹ • (u1Til - u0)) ^ 2 +
        A.deformedNorm ((1 / 2 : ℝ) • (u1Til + u0)) ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, τ * (Ring.inverse B).deformedNorm (f k) ^ 2 := by
  have hA_pos : 0 ≤ A := nonneg_of_coercive hA_sa hνA hA
  have hB_sp : IsStrictlyPositive B := isStrictlyPositive_of_coercive hB_sa hνB hB
  have hC_pos : 0 ≤ C := nonneg_of_coercive hC_sa hνC hC
  induction n with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [zero_add, hsol.1, hsol.2.1, hIcc, Finset.sum_empty, mul_zero, add_zero]
  | succ m ih =>
    have hstep := uniformThreeLevel_step_estimate hC_sa hC_pos hB_sp hA_sa hA_pos hτ hσ hsol
      (by omega : 1 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hstep
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    linarith

private def twoStepRec {α : Type*} (x0 x1 : α) (step : ℕ → α → α → α) : ℕ → α
  | 0 => x0
  | 1 => x1
  | n + 2 => step n (twoStepRec x0 x1 step n) (twoStepRec x0 x1 step (n + 1))

/-- Existence and uniqueness of the solution to the uniform three-level scheme for `0 ≤ σ` and
`0 < τ` when `A, B, C` are self-adjoint and uniformly coercive. -/
theorem existsUnique_uniformThreeLevelSol {C B A : H →L[ℝ] H}
    (hA_sa : IsSelfAdjoint A) {νA : ℝ} (hνA : 0 < νA)
    (hA : ∀ x : H, νA * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hB_sa : IsSelfAdjoint B) {νB : ℝ} (hνB : 0 < νB)
    (hB : ∀ x : H, νB * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ)
    (hC_sa : IsSelfAdjoint C) {νC : ℝ} (hνC : 0 < νC)
    (hC : ∀ x : H, νC * ‖x‖ ^ 2 ≤ ⟪C x, x⟫_ℝ)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (u0 u1Til : H) (f : ℕ → H) :
    ∃! y : ℕ → H, IsUniformThreeLevelSol C B A τ σ u0 u1Til f y := by
  let L : H →L[ℝ] H := (τ ^ 2)⁻¹ • C + (2 * τ)⁻¹ • B + σ • A
  have hL_sa : IsSelfAdjoint L := by
    simp only [L, IsSelfAdjoint, star_add, star_smul, hC_sa.star_eq, hB_sa.star_eq, hA_sa.star_eq,
      star_trivial]
  have hL_coercive : ∀ x : H, ((τ ^ 2)⁻¹ * νC) * ‖x‖ ^ 2 ≤ ⟪L x, x⟫_ℝ := fun x ↦ by
    simp only [L, add_apply, smul_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have h1 : (τ ^ 2)⁻¹ * (νC * ‖x‖ ^ 2) ≤ (τ ^ 2)⁻¹ * ⟪C x, x⟫_ℝ :=
      mul_le_mul_of_nonneg_left (hC x) (by positivity)
    have h2 : 0 ≤ (2 * τ)⁻¹ * ⟪B x, x⟫_ℝ :=
      mul_nonneg (by positivity) ((mul_nonneg hνB.le (sq_nonneg ‖x‖)).trans (hB x))
    have h3 : 0 ≤ σ * ⟪A x, x⟫_ℝ :=
      mul_nonneg hσ ((mul_nonneg hνA.le (sq_nonneg ‖x‖)).trans (hA x))
    linarith
  have hL_sp : IsStrictlyPositive L :=
    isStrictlyPositive_of_coercive hL_sa (by positivity) hL_coercive
  have hscheme_iff : ∀ (n : ℕ) (yPrev yCurr yNext : H),
      (C ((τ ^ 2)⁻¹ • (yNext - (2 : ℝ) • yCurr + yPrev)) +
        B ((2 * τ)⁻¹ • (yNext - yPrev)) +
        A (threeLevelWeight σ yPrev yCurr yNext) = f (n + 1)) ↔
      yNext = Ring.inverse L (f (n + 1) -
        C ((τ ^ 2)⁻¹ • (-(2 : ℝ) • yCurr + yPrev)) -
        B ((2 * τ)⁻¹ • (-yPrev)) -
        A ((1 - 2 * σ) • yCurr + σ • yPrev)) := by
    intro n yPrev yCurr yNext
    have hsplit : C ((τ ^ 2)⁻¹ • (yNext - (2 : ℝ) • yCurr + yPrev)) +
        B ((2 * τ)⁻¹ • (yNext - yPrev)) +
        A (threeLevelWeight σ yPrev yCurr yNext) =
        L yNext + (C ((τ ^ 2)⁻¹ • (-(2 : ℝ) • yCurr + yPrev)) +
          B ((2 * τ)⁻¹ • (-yPrev)) +
          A ((1 - 2 * σ) • yCurr + σ • yPrev)) := by
      have hC1 : yNext - (2 : ℝ) • yCurr + yPrev = yNext + (-(2 : ℝ) • yCurr + yPrev) := by
        module
      have hB1 : yNext - yPrev = yNext + (-yPrev) := by
        module
      have hA1 : threeLevelWeight σ yPrev yCurr yNext =
          σ • yNext + ((1 - 2 * σ) • yCurr + σ • yPrev) := by
        rw [threeLevelWeight_def]
        module
      have hC2 : C ((τ ^ 2)⁻¹ • (yNext - (2 : ℝ) • yCurr + yPrev)) =
          (τ ^ 2)⁻¹ • C yNext + C ((τ ^ 2)⁻¹ • (-(2 : ℝ) • yCurr + yPrev)) := by
        rw [hC1, smul_add, map_add, map_smul]
      have hB2 : B ((2 * τ)⁻¹ • (yNext - yPrev)) =
          (2 * τ)⁻¹ • B yNext + B ((2 * τ)⁻¹ • (-yPrev)) := by
        rw [hB1, smul_add, map_add, map_smul]
      have hA2 : A (threeLevelWeight σ yPrev yCurr yNext) =
          σ • A yNext + A ((1 - 2 * σ) • yCurr + σ • yPrev) := by
        rw [hA1, map_add, map_smul]
      rw [hC2, hB2, hA2]
      simp only [L, add_apply, smul_apply]
      abel
    rw [hsplit]
    constructor
    · intro h
      have h1 : L yNext = f (n + 1) -
          C ((τ ^ 2)⁻¹ • (-(2 : ℝ) • yCurr + yPrev)) -
          B ((2 * τ)⁻¹ • (-yPrev)) -
          A ((1 - 2 * σ) • yCurr + σ • yPrev) := by
        rw [← h]
        abel
      have h2 := congrArg (fun z : H ↦ Ring.inverse L z) h1
      exact (ringInverse_apply_self hL_sp yNext).symm.trans h2
    · intro h
      have h1 : L yNext = f (n + 1) -
          C ((τ ^ 2)⁻¹ • (-(2 : ℝ) • yCurr + yPrev)) -
          B ((2 * τ)⁻¹ • (-yPrev)) -
          A ((1 - 2 * σ) • yCurr + σ • yPrev) := by
        rw [h]
        exact apply_ringInverse_self (D := L) hL_sp _
      rw [h1]
      abel
  let step : ℕ → H → H → H := fun n yPrev yCurr ↦
    Ring.inverse L (f (n + 1) -
      C ((τ ^ 2)⁻¹ • (-(2 : ℝ) • yCurr + yPrev)) -
      B ((2 * τ)⁻¹ • (-yPrev)) -
      A ((1 - 2 * σ) • yCurr + σ • yPrev))
  refine ⟨twoStepRec u0 u1Til step, ⟨rfl, rfl, fun n hn ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    exact (hscheme_iff m (twoStepRec u0 u1Til step m) (twoStepRec u0 u1Til step (m + 1))
      (twoStepRec u0 u1Til step (m + 2))).mpr rfl
  · ext n
    induction n using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · exact hy.1
      · exact hy.2.1
      · have hm : y m = twoStepRec u0 u1Til step m := ih m (by omega)
        have hm1 : y (m + 1) = twoStepRec u0 u1Til step (m + 1) := ih (m + 1) (by omega)
        have hsol_m := (hscheme_iff m (y m) (y (m + 1)) (y (m + 2))).mp
          (hy.2.2 (m + 1) (by omega))
        rw [hsol_m, hm, hm1]
        rfl

end UniformThreeLevelScheme

end Papers.arxiv_2303_00421
