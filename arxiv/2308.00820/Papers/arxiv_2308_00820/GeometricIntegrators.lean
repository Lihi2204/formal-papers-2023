module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Blanco, F. Jiménez Alburquerque, J. de
   Lucas, C. Sardón, "Geometry preserving numerical methods for physical systems with
   finite-dimensional Lie algebras", arXiv:2308.00820, https://arxiv.org/abs/2308.00820, DOI:
   https://doi.org/10.1007/s00332-023-10000-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.DysonSeries
public import PaperLib.Geometry.Lie.Magnus
public import PaperLib.NumericalAnalysis.TimeIntegration.LieGroupIntegrators
public import PaperLib.NumericalAnalysis.TimeIntegration.MagnusOrderFour
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMK
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMKOrderFour

/-!
# Numerical Methods on Matrix Lie Groups and Automorphic Lie Systems

This module formalizes Sections 3 and 4 of L. Blanco, F. Jiménez Alburquerque, J. de Lucas, and
C. Sardón, *"Geometry preserving numerical methods for physical systems with finite-dimensional
Lie algebras"* (`arXiv:2308.00820v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Section 3 (One-step error definitions, Magnus 1954 theorem, and recentering recursion)**:
  uniform grid times `gridTime`, one-step local truncation error `localTruncationError`, max-norm
  global error `maxNormGlobalError`, the Magnus differential equation equivalence
  `magnus_1954_ode_iff` (`‖Ω(t)‖ < π`), the Bernoulli inverse differential exponential series
  `magnusDexpInv_bernoulli_tsum`, the Magnus expansion identity `magnus_1954_series_solution`
  (`exp (magnusSum A t) = dysonSeries A t`), the cocycle recentering recursion
  `dysonSeries_recentering` (`Y_{k+1} = exp(Ω_k) Y_k`), and closed Lie-subgroup permanence
  `generalLieGroupMethod_permanence`.
* **Section 3.1 (Magnus methods)**: explicit formulas `magnus_H0_eq`, `magnus_H1_eq`, and
  `magnus_H2_eq` for the first three Magnus terms `H_0, H_1, H_2` (with repaired nested integral
  bounds in `H_2`), abelian collapse `magnus_commuting_collapse` when `[A(s₁), A(s₂)] = 0`,
  closed Lie-subgroup permanence, `O(h^3)` / `O(h^2)` error bounds for second-order midpoint
  Magnus (`Magnus 2`), and `O(h^5)` / `O(h^4)` error bounds for fourth-order Blanes–Casas–Ros
  Magnus (`Magnus 4`).
* **Section 3.2 (Runge–Kutta–Munthe-Kaas methods)**: general `s`-stage RKMK equations, unconditional
  Lie-subalgebra permanence `rkmk_permanence` and closed Lie-subgroup permanence
  `rkmk_group_permanence`, truncation order condition `j ≥ p - 2`, truncated inverse differential
  exponential `rkmk4_dexpInvTrunc_eq`, explicit 4-stage `RKMK4` formulas `rkmk4_explicit_inc_eq`
  with `O(h^5)` local and `O(h^4)` global error bounds, and exact agreement of explicit midpoint
  `RK2-MK` with `Magnus 2`.
* **Section 4 (Geometric integrators for automorphic Lie systems)**: the repaired incremental
  group-and-manifold rollout `Y_{k+1} = exp(Ω_k) Y_k`, `x_{k+1} = φ(exp(Ω_k), x_k)`, proving
  `x_k = Y_k • x_0`, Lie group permanence `Y_k ∈ K`, orbit/manifold permanence `x_k ∈ K • x_0`,
  first-integral conservation `I(x_k) = I(x_0)`, and `O(h^2)` / `O(h^4)` manifold convergence
  for `Magnus 2`, `Magnus 4`, and `RKMK4`.
-/

public section

namespace Papers.arxiv_2308_00820

open Filter Manifold MeasureTheory Metric Nat Set TauCeti TauCeti.Lie Topology
open scoped BigOperators Interval Manifold NNReal Topology

noncomputable section

/-! ### 1. One-Step Error Definitions, Magnus (1954) Theorem, and Recentering -/

section OneStepErrors

/-- Fixed-step grid time `t_k = a + k * h`. -/
@[expose] def gridTime (a h : ℝ) (k : ℕ) : ℝ :=
  a + (k : ℝ) * h

theorem gridTime_def (a h : ℝ) (k : ℕ) : gridTime a h k = a + (k : ℝ) * h := rfl

@[simp]
theorem gridTime_zero (a h : ℝ) : gridTime a h 0 = a := by
  simp [gridTime]

theorem gridTime_succ (a h : ℝ) (k : ℕ) : gridTime a h (k + 1) = gridTime a h k + h := by
  simp only [gridTime, Nat.cast_add, Nat.cast_one]
  ring

/-- Local truncation error `E_h = ‖step t h (x t) - x (t + h)‖` of a one-step numerical method
evaluated from the exact state `x t` over step size `h`. -/
@[expose] def localTruncationError {E : Type*} [NormedAddCommGroup E]
    (step : ℝ → ℝ → E → E) (x : ℝ → E) (t h : ℝ) : ℝ :=
  ‖step t h (x t) - x (t + h)‖

theorem localTruncationError_def {E : Type*} [NormedAddCommGroup E]
    (step : ℝ → ℝ → E → E) (x : ℝ → E) (t h : ℝ) :
    localTruncationError step x t h = ‖step t h (x t) - x (t + h)‖ := rfl

@[simp]
theorem localTruncationError_apply {E : Type*} [NormedAddCommGroup E]
    (step : ℝ → ℝ → E → E) (x : ℝ → E) (t h : ℝ) :
    localTruncationError step x t h = ‖step t h (x t) - x (t + h)‖ := rfl

theorem localTruncationError_nonneg {E : Type*} [NormedAddCommGroup E]
    (step : ℝ → ℝ → E → E) (x : ℝ → E) (t h : ℝ) :
    0 ≤ localTruncationError step x t h :=
  norm_nonneg _

/-- Maximum-norm global error `E_𝒩 = max_{k=1,...,𝒩} ‖x(t_k) - x_k‖` over grid steps `1 ≤ k ≤ N`
(vanishing at `N = 0`). -/
@[expose] def maxNormGlobalError {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) (xNum : ℕ → E) (a h : ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).sup fun k ↦ ‖x (gridTime a h k) - xNum k‖₊ : ℝ≥0) : ℝ)

theorem maxNormGlobalError_def {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) (xNum : ℕ → E) (a h : ℝ) (N : ℕ) :
    maxNormGlobalError x xNum a h N =
      (((Finset.Icc 1 N).sup fun k ↦ ‖x (gridTime a h k) - xNum k‖₊ : ℝ≥0) : ℝ) := rfl

@[simp]
theorem maxNormGlobalError_zero {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) (xNum : ℕ → E) (a h : ℝ) :
    maxNormGlobalError x xNum a h 0 = 0 := by
  simp [maxNormGlobalError]

theorem maxNormGlobalError_nonneg {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) (xNum : ℕ → E) (a h : ℝ) (N : ℕ) :
    0 ≤ maxNormGlobalError x xNum a h N :=
  NNReal.coe_nonneg _

theorem norm_sub_le_maxNormGlobalError {E : Type*} [NormedAddCommGroup E]
    (x : ℝ → E) (xNum : ℕ → E) (a h : ℝ) {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ‖x (gridTime a h k) - xNum k‖ ≤ maxNormGlobalError x xNum a h N := by
  have hmem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkN⟩
  exact_mod_cast Finset.le_sup (f := fun j ↦ ‖x (gridTime a h j) - xNum j‖₊) hmem

theorem maxNormGlobalError_le {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {xNum : ℕ → E} {a h B : ℝ} (hB : 0 ≤ B) {N : ℕ}
    (hk : ∀ k ∈ Finset.Icc 1 N, ‖x (gridTime a h k) - xNum k‖ ≤ B) :
    maxNormGlobalError x xNum a h N ≤ B := by
  rw [maxNormGlobalError_def]
  have hsup : ((Finset.Icc 1 N).sup fun k ↦ ‖x (gridTime a h k) - xNum k‖₊) ≤ ⟨B, hB⟩ := by
    refine Finset.sup_le fun k hmem ↦ ?_
    exact_mod_cast hk k hmem
  exact_mod_cast hsup

end OneStepErrors

section MagnusTheoremAndRecentering

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Magnus (1954) Differential Equation Equivalence**: in a complete normed real algebra `R`,
for `‖Ω t‖ < π`, `t ↦ exp (Ω t)` satisfies `Y'(t) = A(t) * exp (Ω t)` within `S` at `t` if and
only if `Ω'(t) = dexp⁻¹_{Ω(t)}(A(t))`. -/
theorem magnus_1954_ode_iff {Ω : ℝ → R} {Ω' A : R} {S : Set ℝ} {t : ℝ}
    (hΩ : HasDerivWithinAt Ω Ω' S t) (hS : UniqueDiffWithinAt ℝ S t) (hnorm : ‖Ω t‖ < Real.pi) :
    HasDerivWithinAt (fun s ↦ NormedSpace.exp (Ω s)) (A * NormedSpace.exp (Ω t)) S t ↔
      Ω' = LieGroup.magnusDexpInv (Ω t) A :=
  LieGroup.hasDerivWithinAt_exp_iff_hasDerivWithinAt_magnusODE hΩ hS hnorm

/-- **Bernoulli Series Expansion of `dexp⁻¹`**: for `‖Ω‖ < π` and `H ∈ R`,
`dexp⁻¹_Ω(H) = ∑' j, (B_j / j!) • ad_Ω^j(H)`. -/
theorem magnusDexpInv_bernoulli_tsum {Ω : R} (hΩ : ‖Ω‖ < Real.pi) (H : R) :
    LieGroup.magnusDexpInv Ω H =
      ∑' j : ℕ,
        ((bernoulli j / j.factorial : ℚ) : ℝ) • ((TauCeti.Lie.continuousCommutator ℝ Ω) ^ j) H := by
  have had : ‖TauCeti.Lie.continuousCommutator ℝ Ω‖ < 2 * Real.pi :=
    (LieGroup.norm_continuousCommutator_le Ω).trans_lt (by linarith)
  rw [LieGroup.magnusDexpInv_def, NormedSpace.bernoulliDivExpSubOne_def]
  exact (ContinuousLinearMap.apply ℝ R H).map_tsum (NormedSpace.summable_bernoulliDivExpSubOne had)

/-- **Magnus Series Representation**: for `A` continuous on `[0, T]` with `∫₀ᵀ ‖A‖ < 1 / 2`,
the Magnus series `Ω(t) = magnusSum A t` vanishes at `0`, solves the Magnus ODE
`Ω'(t) = dexp⁻¹_{Ω(t)}(A(t))` on `[0, T]`, and satisfies `exp (Ω(t)) = dysonSeries A t`. -/
theorem magnus_1954_series_solution {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2) :
    LieGroup.magnusSum A 0 = 0 ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt (LieGroup.magnusSum A)
          (LieGroup.magnusDexpInv (LieGroup.magnusSum A t) (A t)) (Icc 0 T) t) ∧
      EqOn (fun t ↦ NormedSpace.exp (LieGroup.magnusSum A t)) (LieGroup.dysonSeries A) (Icc 0 T) :=
  ⟨LieGroup.magnusSum_zero A,
    fun _ ht ↦ LieGroup.hasDerivWithinAt_magnusSum hT hA hbound ht,
    LieGroup.exp_magnusSum_eq_dysonSeries hT hA hbound⟩

/-- **First-Order Canonical Coordinate Recentering**: along `[0, T]`, the exact propagator
`Y(t) = dysonSeries A t` satisfies `Y(t + h) = dysonSeries (u ↦ A (t + u)) h * Y(t)`, motivating
the step-by-step recentered recursion `Y_{k+1} = exp(Ω_k) * Y_k`. -/
theorem dysonSeries_recentering {A : ℝ → R} {T t h : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (ht : t ∈ Icc 0 T) (hh : 0 ≤ h) (hth : t + h ≤ T) :
    LieGroup.dysonSeries A (t + h) =
      LieGroup.dysonSeries (fun u ↦ A (t + u)) h * LieGroup.dysonSeries A t :=
  NumericalAnalysis.dysonSeries_add_eq_dysonSeries_shift_mul hT hA ht hh hth

/-- **Closed Lie-Subgroup Permanence for General Lie Group Methods**: if `K ≤ Rˣ` is a closed
subgroup of units of a finite-dimensional normed real algebra and every increment
`Ω (t₀ + k * h) h` (`k < M`) lies in `lieSubalgebraOfSubgroup K`, then every rollout iterate
`Y_k = lieGroupExpRollout Ω t₀ h Y₀ k` (`k ≤ M`) stays in `K`. -/
theorem generalLieGroupMethod_permanence [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {Ω : ℝ → ℝ → R} {t₀ h : ℝ} {Y₀ : Rˣ} {M : ℕ} (hY₀ : Y₀ ∈ K)
    (hΩ : ∀ k < M,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (Ω (t₀ + k * h) h) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K) :
    ∀ k ≤ M, NumericalAnalysis.lieGroupExpRollout Ω t₀ h Y₀ k ∈ K :=
  NumericalAnalysis.lieGroupExpRollout_mem_of_mem_lieSubalgebra hK hY₀ hΩ

end MagnusTheoremAndRecentering

/-! ### 2. Section 3.1: Magnus Expansion Terms, Magnus 2, and Magnus 4 -/

section MagnusMethods

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

omit [CompleteSpace R] in
/-- **First Magnus Term `H_0(t)`**: `magnusTerm A 1 t = ∫ ξ₁ in 0..t, A ξ₁`. -/
theorem magnus_H0_eq (A : ℝ → R) (t : ℝ) :
    LieGroup.magnusTerm A 1 t = ∫ ξ₁ in (0 : ℝ)..t, A ξ₁ :=
  LieGroup.magnusTerm_one A t

omit [CompleteSpace R] in
/-- **Second Magnus Term `H_1(t)`**:
`magnusTerm A 2 t = -(1 / 2) • ∫ ξ₁ in 0..t, [∫ ξ₂ in 0..ξ₁, A ξ₂, A ξ₁]`. -/
theorem magnus_H1_eq (A : ℝ → R) (t : ℝ) :
    LieGroup.magnusTerm A 2 t = -(1 / 2 : ℝ) •
      ∫ ξ₁ in (0 : ℝ)..t,
        ((∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) * A ξ₁ - A ξ₁ * ∫ ξ₂ in (0 : ℝ)..ξ₁, A ξ₂) := by
  rw [LieGroup.magnusTerm_two, neg_smul, ← smul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun ξ₁ _ ↦ ?_
  rw [LieGroup.magnusTerm_one]
  noncomm_ring

omit [CompleteSpace R] in
/-- **Third Magnus Term `H_2(t)`**: nested commutator integral formula
`H_2(t) = ∫ ξ₁ in 0..t, ((-1 / 2) • [H_1(ξ₁), A(ξ₁)] + (1 / 12) • [H_0(ξ₁), [H_0(ξ₁), A(ξ₁)]])`
with nested integration domains `0 ≤ ξ₃ ≤ ξ₂ ≤ ξ₁ ≤ t`. -/
theorem magnus_H2_eq (A : ℝ → R) (t : ℝ) :
    LieGroup.magnusTerm A 3 t = ∫ ξ₁ in (0 : ℝ)..t,
      ((-1 / 2 : ℝ) • (LieGroup.magnusTerm A 2 ξ₁ * A ξ₁ - A ξ₁ * LieGroup.magnusTerm A 2 ξ₁) +
        (1 / 12 : ℝ) •
          (LieGroup.magnusTerm A 1 ξ₁ *
              (LieGroup.magnusTerm A 1 ξ₁ * A ξ₁ - A ξ₁ * LieGroup.magnusTerm A 1 ξ₁) -
            (LieGroup.magnusTerm A 1 ξ₁ * A ξ₁ - A ξ₁ * LieGroup.magnusTerm A 1 ξ₁) *
              LieGroup.magnusTerm A 1 ξ₁)) :=
  LieGroup.magnusTerm_three A t

/-- **Abelian Collapse of Magnus Series**: when `[A(s₁), A(s₂)] = 0` on `[0, T]` and
`∫₀ᵀ ‖A‖ < 1 / 2`, `magnusSum A t = ∫₀ᵗ A(s) ds` and `dysonSeries A t = exp (∫₀ᵗ A(s) ds)`. -/
theorem magnus_commuting_collapse {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    (hcomm : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, Commute (A s₁) (A s₂))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    LieGroup.magnusSum A t = ∫ s in (0 : ℝ)..t, A s ∧
      LieGroup.dysonSeries A t = NormedSpace.exp (∫ s in (0 : ℝ)..t, A s) :=
  ⟨LieGroup.magnusSum_eq_integral_of_commute hT hA_cont hcomm ht,
    LieGroup.dysonSeries_eq_exp_integral_of_commute hT hA_cont hbound hcomm ht⟩

/-- **Magnus 2 (`\eqref{met.mag2}`) Lie-Group Permanence**: if `A` takes values in the Lie
algebra of a closed subgroup `K ≤ Rˣ`, then the midpoint Magnus rollout stays in `K`. -/
theorem magnus2_group_permanence [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {A : ℝ → R} {t₀ h : ℝ} {Y₀ : Rˣ} {M : ℕ} (hY₀ : Y₀ ∈ K)
    (hA : ∀ k < M,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (A (t₀ + k * h + h / 2)) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K) :
    ∀ k ≤ M,
      NumericalAnalysis.lieGroupExpRollout (NumericalAnalysis.magnus2Gen A) t₀ h Y₀ k ∈ K := by
  refine generalLieGroupMethod_permanence hK hY₀ fun k hk ↦ ?_
  rw [NumericalAnalysis.magnus2Gen_apply, map_smul]
  exact (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K).smul_mem h (hA k hk)

/-- **Magnus 2 (`\eqref{met.mag2}`) Local Truncation Error `O(h^3)`**:
`localTruncationError (magnus2Step A) (dysonSeries A) t h ≤ C * h ^ 3 * ‖dysonSeries A t‖`. -/
theorem magnus2_localTruncationError_le {A A' A'' : ℝ → R} {T t h M₀ M₁ M₂ : ℝ}
    (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA''_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀)
    (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂)
    (hbound : h * M₀ < 1 / 2) :
    localTruncationError (NumericalAnalysis.magnus2Step A) (LieGroup.dysonSeries A) t h ≤
      Real.exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) * h ^ 3 *
        ‖LieGroup.dysonSeries A t‖ := by
  have hT_nn : 0 ≤ T := by linarith
  have ht_mem : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
  rw [localTruncationError_apply, dysonSeries_recentering hT_nn hA_cont ht_mem hh htT]
  exact NumericalAnalysis.norm_magnus2Step_local_le hh ht0 htT hA_cont hA' hA''_deriv
    hM₀ hM₁ hM₂ hbound (LieGroup.dysonSeries A t)

/-- **Magnus 2 (`\eqref{met.mag2}`) Max-Norm Global Convergence `O(h^2)`**:
over `N` steps with `N * h ≤ T`, the max-norm global error `E_𝒩` is bounded by `O(h^2)`. -/
theorem magnus2_maxNormGlobalError_le {A A' A'' : ℝ → R} {T h M₀ M₁ M₂ : ℝ}
    (hh : 0 ≤ h) (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA''_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀)
    (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂)
    (hbound : h * M₀ < 1 / 2) {N : ℕ} (hNT : (N : ℝ) * h ≤ T) :
    maxNormGlobalError (LieGroup.dysonSeries A) (NumericalAnalysis.magnus2Rollout A 0 h 1) 0 h N ≤
      ‖(1 : R)‖ * Real.exp (T * M₀) *
        (Real.exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3)) * T * h ^ 2 := by
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hh).trans hNT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  refine maxNormGlobalError_le (by positivity) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hkT : (k : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2) hh).trans hNT
  rw [norm_sub_rev]
  simpa [gridTime] using NumericalAnalysis.norm_magnus2Rollout_sub_dysonSeries_le
    hh hA_cont hA' hA''_deriv hM₀ hM₁ hM₂ hbound hkT

omit [CompleteSpace R] in
/-- Algebraic equivalence between `NumericalAnalysis.magnus4Gen` and the paper's midpoint Taylor
formula `h a₀ + h³ (a₂ - [a₀, a₁])` with `a₀ = A(t_{1/2})`, `a₁ = A'(t_{1/2})/12`,
`a₂ = A''(t_{1/2})/24` (`\eqref{met.mag4}`). -/
theorem magnus4Gen_eq_paper_form (A A' A'' : ℝ → R) (t h : ℝ) :
    let tHalf := t + h / 2
    let a₀ := A tHalf
    let a₁ := (1 / 12 : ℝ) • A' tHalf
    let a₂ := (1 / 24 : ℝ) • A'' tHalf
    NumericalAnalysis.magnus4Gen A A' A'' t h = h • a₀ + h ^ 3 • (a₂ - (a₀ * a₁ - a₁ * a₀)) := by
  intro tHalf a₀ a₁ a₂
  rw [NumericalAnalysis.magnus4Gen_def]
  dsimp only [tHalf, a₀, a₁, a₂]
  simp only [smul_sub, smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  module

/-- **Magnus 4 (`\eqref{met.mag4}`) Lie-Group Permanence**: if `A` takes values in the Lie
algebra `𝔤` of a closed subgroup `K ≤ Rˣ`, then the fourth-order Magnus rollout stays in `K`. -/
theorem magnus4_group_permanence [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {A A' A'' : ℝ → R} {t₀ h : ℝ} {Y₀ : Rˣ} {M : ℕ} (hY₀ : Y₀ ∈ K)
    (hA : ∀ s : ℝ,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (A s) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K)
    (hA' : ∀ s : ℝ, HasDerivAt A (A' s) s)
    (hA'' : ∀ k < M, HasDerivAt A' (A'' (t₀ + k * h + h / 2)) (t₀ + k * h + h / 2)) :
    ∀ k ≤ M,
      NumericalAnalysis.lieGroupExpRollout
        (NumericalAnalysis.magnus4Gen A A' A'') t₀ h Y₀ k ∈ K := by
  let g : LieSubalgebra ℝ R :=
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K).map
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLieHom
  have hg_closed : IsClosed (g : Set R) := g.toSubmodule.isClosed_of_finiteDimensional
  have hAg : ∀ s : ℝ, A s ∈ g := fun s ↦
    ⟨(TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (A s), hA s,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).apply_symm_apply _⟩
  refine generalLieGroupMethod_permanence hK hY₀ fun k hk ↦ ?_
  have hmem := NumericalAnalysis.magnus4Gen_mem_of_isClosed g hg_closed hAg hA'
    (t₀ + k * h) h (hA'' k hk)
  rcases hmem with ⟨v, hv, hv_eq⟩
  have hsymm : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm
      (NumericalAnalysis.magnus4Gen A A' A'' (t₀ + k * h) h) = v := by
    rw [← hv_eq]
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm_apply_apply v
  rwa [hsymm]

/-- **Magnus 4 (`\eqref{met.mag4}`) Local Truncation Error `O(h^5)`**:
`localTruncationError (magnus4Step A A' A'') (dysonSeries A) t h ≤
C * h ^ 5 * ‖dysonSeries A t‖`. -/
theorem magnus4_localTruncationError_le {A A' A'' A''' A'''' : ℝ → R}
    {T t h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA'' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hA''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A'' (A''' s) (Icc 0 T) s)
    (hA'''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A''' (A'''' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂) (hM₃ : ∀ s ∈ Icc 0 T, ‖A''' s‖ ≤ M₃)
    (hM₄ : ∀ s ∈ Icc 0 T, ‖A'''' s‖ ≤ M₄)
    (hbound : h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) < 1) :
    localTruncationError (NumericalAnalysis.magnus4Step A A' A'') (LieGroup.dysonSeries A) t h ≤
      Real.exp 1 *
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5) * h ^ 5 *
        ‖LieGroup.dysonSeries A t‖ := by
  have hT_nn : 0 ≤ T := by linarith
  have ht_mem : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
  rw [localTruncationError_apply, dysonSeries_recentering hT_nn hA_cont ht_mem hh htT]
  exact NumericalAnalysis.norm_magnus4Step_local_le hh ht0 htT hA_cont hA' hA'' hA''' hA''''
    hM₀ hM₁ hM₂ hM₃ hM₄ hbound (LieGroup.dysonSeries A t)

/-- **Magnus 4 (`\eqref{met.mag4}`) Max-Norm Global Convergence `O(h^4)`**:
over `N` steps with `N * h ≤ T`, the max-norm global error `E_𝒩` is bounded by `O(h^4)`. -/
theorem magnus4_maxNormGlobalError_le {A A' A'' A''' A'''' : ℝ → R}
    {T h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA'' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hA''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A'' (A''' s) (Icc 0 T) s)
    (hA'''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A''' (A'''' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂) (hM₃ : ∀ s ∈ Icc 0 T, ‖A''' s‖ ≤ M₃)
    (hM₄ : ∀ s ∈ Icc 0 T, ‖A'''' s‖ ≤ M₄)
    (hbound : h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) < 1)
    {N : ℕ} (hNT : (N : ℝ) * h ≤ T) :
    let C_loc : ℝ := Real.exp 1 *
      (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
        5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5)
    maxNormGlobalError (LieGroup.dysonSeries A)
        (NumericalAnalysis.magnus4Rollout A A' A'' 0 h 1) 0 h N ≤
      ‖(1 : R)‖ * Real.exp (T * (M₀ + 1)) * C_loc * T * h ^ 4 := by
  intro C_loc
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hh).trans hNT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hT_nn⟩)
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ 0 ⟨le_rfl, hT_nn⟩)
  have hC_nn : 0 ≤ C_loc := by dsimp [C_loc]; positivity
  refine maxNormGlobalError_le (by positivity) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hkT : (k : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2) hh).trans hNT
  rw [norm_sub_rev]
  simpa [gridTime] using NumericalAnalysis.norm_magnus4Rollout_sub_dysonSeries_le
    hh hA_cont hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ hbound hkT

end MagnusMethods

/-! ### 3. Section 3.2: Runge–Kutta–Munthe-Kaas (RKMK) Methods -/

section RKMKMethods

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

omit [CompleteSpace R] in
/-- **General `s`-Stage RKMK Equations and Lie-Algebra Permanence**:
if `A(u)` lies in a Lie subalgebra `g ≤ R` for all `u`, then every stage `F_i` and the step
increment `Θ` belong to `g` (for any truncation `N`).
(Note: `dexpInvTrunc N` sums `m = 0, ..., N - 1`, corresponding to paper truncation index
`j = N - 1`, so Munthe-Kaas's `j ≥ p - 2` reads `N ≥ p - 1`.) -/
theorem rkmk_permanence {s : ℕ}
    (T : ButcherTableau s) (N : ℕ)
    (g : LieSubalgebra ℝ R) {A : ℝ → R} (hAg : ∀ u : ℝ, A u ∈ g) (t h : ℝ) :
    (∀ i : Fin s, T.rkmkStagesF N A t h i ∈ g) ∧ T.rkmkExplicitInc N A t h ∈ g :=
  ⟨fun i ↦ T.rkmkStagesF_mem g N hAg t h i, T.rkmkExplicitInc_mem g N hAg t h⟩

/-- **RKMK Closed Lie-Subgroup Permanence**: every iterate of
`lieGroupExpRollout (T.rkmkExplicitInc N A) t₀ h Y₀` stays in any closed subgroup `K ≤ Rˣ` whose Lie
algebra contains `A(u)`. -/
theorem rkmk_group_permanence [FiniteDimensional ℝ R] {s : ℕ}
    (T : ButcherTableau s) (N : ℕ)
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {A : ℝ → R} {t₀ h : ℝ} {Y₀ : Rˣ} {M : ℕ} (hY₀ : Y₀ ∈ K)
    (hA : ∀ u : ℝ,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (A u) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K) :
    ∀ k ≤ M,
      NumericalAnalysis.lieGroupExpRollout (T.rkmkExplicitInc N A) t₀ h Y₀ k ∈ K :=
  T.rkmkExplicitRollout_mem_of_mem_lieSubalgebra N hK hY₀ hA

/-- **RKMK Truncation Order Criterion (`j ≥ p - 2` at `p = 4`, i.e., `3 ≤ N`)**:
for any explicit, node-consistent, order-4 Butcher tableau `T` with nodes in `[0, 1]` and any
truncation `N ≥ 3`, `T.rkmkExplicitInc N A t h` matches `magnus4Gen A A' A'' t h` to `O(h^5)`,
and the resulting rollout achieves `O(h^4)` max-norm global error. -/
theorem rkmk_orderFour_truncation_bounds {s : ℕ} (T : ButcherTableau s) {N : ℕ} (hN : 3 ≤ N)
    (hT_exp : T.IsExplicit) (hT_nc : T.IsNodeConsistent) (hT_ord : T.IsOrderFour)
    (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    {A A' A'' A''' A'''' : ℝ → R} {T_end h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) < 1 / 2)
    {M_steps : ℕ} (hMT : (M_steps : ℝ) * h ≤ T_end) :
    let C_loc : ℝ := Real.exp 1 *
      (ButcherTableau.rkmkOrderFourIncConst T.rowSumNorm T.weightNorm M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5))
    maxNormGlobalError (LieGroup.dysonSeries A)
        (T.rkmkExplicitRollout N A 0 h 1) 0 h M_steps ≤
      ‖(1 : R)‖ * Real.exp (T_end * max (T.weightNorm * (2 * M₀)) M₀) * C_loc * T_end * h ^ 4 := by
  intro C_loc
  have hT_nn : 0 ≤ T_end := (mul_nonneg (Nat.cast_nonneg M_steps) hh).trans hMT
  have h0m : (0 : ℝ) ∈ Icc 0 T_end := ⟨le_rfl, hT_nn⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 h0m)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0m)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0m)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 h0m)
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ 0 h0m)
  have hrc := ButcherTableau.rkmkOrderFourIncConst_nonneg
    T.rowSumNorm_nonneg T.weightNorm_nonneg hM₀_nn hM₁_nn hM₂_nn hM₃_nn hM₄_nn
  have hC_nn : 0 ≤ C_loc := by dsimp [C_loc]; positivity
  refine maxNormGlobalError_le (by positivity) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hkT : (k : ℝ) * h ≤ T_end :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2) hh).trans hMT
  rw [norm_sub_rev]
  simpa [gridTime] using T.norm_rkmkExplicitRollout_orderFour_sub_dysonSeries_le
    hN hT_exp hT_nc hT_ord hc hh hA_cont hA' hA'' hA''' hA''''
    hM₀ hM₁ hM₂ hM₃ hM₄ hbound hkT

omit [CompleteSpace R] in
/-- **Truncated Inverse Differential Exponential at `j = 2` (`N = 3`, `\eqref{dexp.2}`)**:
`dexpInvTrunc 3 Ω A = A - (1 / 2) • [Ω, A] + (1 / 12) • [Ω, [Ω, A]]`. -/
theorem rkmk4_dexpInvTrunc_eq (Ω A : R) :
    NumericalAnalysis.dexpInvTrunc 3 Ω A =
      A - (1 / 2 : ℝ) • (Ω * A - A * Ω) +
        (1 / 12 : ℝ) • (Ω * (Ω * A - A * Ω) - (Ω * A - A * Ω) * Ω) :=
  NumericalAnalysis.dexpInvTrunc_three_order Ω A

omit [CompleteSpace R] in
/-- **Explicit 4-Stage RKMK4 Recursion (`\eqref{RKMK4}`)**:
unfolds `classicalRK4Tableau.rkmkExplicitInc 3 A t h` into the four explicit stages
`F₁, F₂, F₃, F₄` and generator `Θ = (h / 6) • (F₁ + 2 • F₂ + 2 • F₃ + F₄)`. -/
theorem rkmk4_explicit_inc_eq (A : ℝ → R) (t h : ℝ) :
    let F₁ := A t
    let F₂ := NumericalAnalysis.dexpInvTrunc 3 ((h / 2) • F₁) (A (t + h / 2))
    let F₃ := NumericalAnalysis.dexpInvTrunc 3 ((h / 2) • F₂) (A (t + h / 2))
    let F₄ := NumericalAnalysis.dexpInvTrunc 3 (h • F₃) (A (t + h))
    NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 A t h =
      (h / 6) • (F₁ + (2 : ℝ) • F₂ + (2 : ℝ) • F₃ + F₄) :=
  NumericalAnalysis.rkmkExplicitInc_classicalRK4_three A t h

/-- **RKMK4 (`\eqref{RKMK4}`) Local Truncation Error `O(h^5)`**:
`localTruncationError (classicalRK4Tableau.rkmkExplicitStep 3 A) (dysonSeries A) t h ≤
C * h ^ 5 * ‖dysonSeries A t‖`. -/
theorem rkmk4_localTruncationError_le {A A' A'' A''' A'''' : ℝ → R}
    {T_end t h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * (6 * M₀) < 1 / 2) :
    localTruncationError
        (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitStep 3 A)
        (LieGroup.dysonSeries A) t h ≤
      Real.exp 1 *
        (ButcherTableau.rkmkOrderFourIncConst 1 1 M₀ M₁ M₂ M₃ M₄ +
          (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
            5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5)) * h ^ 5 *
        ‖LieGroup.dysonSeries A t‖ := by
  have hT_nn : 0 ≤ T_end := by linarith
  have ht_mem : t ∈ Icc 0 T_end := ⟨ht0, by linarith⟩
  rw [localTruncationError_apply, dysonSeries_recentering hT_nn hA_cont ht_mem hh htT]
  exact NumericalAnalysis.norm_rkmkExplicitStep_classicalRK4_local_le
    hh ht0 htT hA_cont hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ hbound (LieGroup.dysonSeries A t)

/-- **RKMK4 (`\eqref{RKMK4}`) Max-Norm Global Convergence `O(h^4)`**:
over `N` steps with `N * h ≤ T_end`, the max-norm global error `E_𝒩` is bounded by `O(h^4)`. -/
theorem rkmk4_maxNormGlobalError_le {A A' A'' A''' A'''' : ℝ → R}
    {T_end h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * (6 * M₀) < 1 / 2)
    {N : ℕ} (hNT : (N : ℝ) * h ≤ T_end) :
    let C_loc : ℝ := Real.exp 1 *
      (ButcherTableau.rkmkOrderFourIncConst 1 1 M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5))
    maxNormGlobalError (LieGroup.dysonSeries A)
        (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitRollout 3 A 0 h 1) 0 h N ≤
      ‖(1 : R)‖ * Real.exp (T_end * (2 * M₀)) * C_loc * T_end * h ^ 4 := by
  intro C_loc
  have hT_nn : 0 ≤ T_end := (mul_nonneg (Nat.cast_nonneg N) hh).trans hNT
  have h0m : (0 : ℝ) ∈ Icc 0 T_end := ⟨le_rfl, hT_nn⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 h0m)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0m)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0m)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 h0m)
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ 0 h0m)
  have hrc := ButcherTableau.rkmkOrderFourIncConst_nonneg
    (ρ := 1) (W := 1) zero_le_one zero_le_one hM₀_nn hM₁_nn hM₂_nn hM₃_nn hM₄_nn
  have hC_nn : 0 ≤ C_loc := by dsimp [C_loc]; positivity
  refine maxNormGlobalError_le (by positivity) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hkT : (k : ℝ) * h ≤ T_end :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2) hh).trans hNT
  rw [norm_sub_rev]
  simpa [gridTime] using NumericalAnalysis.norm_rkmkExplicitRollout_classicalRK4_sub_dysonSeries_le
    hh hA_cont hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ hbound hkT

omit [CompleteSpace R] in
/-- **Explicit Midpoint RK2-MK Coincides with Magnus 2**:
with `explicitMidpointTableau` (`c = (0, 1/2)`, `a₁₀ = 1/2`, `b = (0, 1)`) and zeroth-order
`dexp⁻¹` truncation (`j_paper = 0`, `N = 1`), RKMK recovers `Magnus 2` identically. -/
theorem rkmk2_explicitMidpoint_eq_magnus2 (A : ℝ → R) (t h : ℝ) (Y : R) :
    NumericalAnalysis.explicitMidpointTableau.rkmkExplicitInc 1 A t h =
        NumericalAnalysis.magnus2Gen A t h ∧
      NumericalAnalysis.explicitMidpointTableau.rkmkExplicitStep 1 A t h Y =
        NumericalAnalysis.magnus2Step A t h Y := by
  refine ⟨NumericalAnalysis.rkmkExplicitInc_explicitMidpoint_one A t h, ?_⟩
  rw [ButcherTableau.rkmkExplicitStep_apply,
    NumericalAnalysis.rkmkExplicitInc_explicitMidpoint_one,
    NumericalAnalysis.magnus2Step_apply, NumericalAnalysis.magnus2Gen_apply]

end RKMKMethods

/-! ### 4. Section 4: Geometric Integrators for Automorphic Lie Systems -/

section AutomorphicLieSystemIntegrators

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Automorphic Lie System Group Rollout (`Definition \label{MetodosLS}` /
`Algorithm \label{ForcedAlgorithm}`)**:
updates `Y_{k+1} = expUnit (Ω (t₀ + k * h) h) * Y_k` in `Rˣ` from `Y_0 = Y₀`. -/
@[expose] def automorphicGroupRollout (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (Y₀ : Rˣ) : ℕ → Rˣ :=
  NumericalAnalysis.lieGroupExpRollout Ω t₀ h Y₀

theorem automorphicGroupRollout_def (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (Y₀ : Rˣ) :
    automorphicGroupRollout Ω t₀ h Y₀ = NumericalAnalysis.lieGroupExpRollout Ω t₀ h Y₀ := rfl

@[simp]
theorem automorphicGroupRollout_zero (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (Y₀ : Rˣ) :
    automorphicGroupRollout Ω t₀ h Y₀ 0 = Y₀ := rfl

@[simp]
theorem automorphicGroupRollout_succ (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (Y₀ : Rˣ) (k : ℕ) :
    automorphicGroupRollout Ω t₀ h Y₀ (k + 1) =
      TauCeti.expUnit (Ω (t₀ + k * h) h) * automorphicGroupRollout Ω t₀ h Y₀ k := rfl

/-- **Repaired Incremental State-Space Rollout (`Definition \label{MetodosLS}` /
`Algorithm \label{ForcedAlgorithm}`)**:
updates `x_{k+1} = φ(expUnit (Ω (t₀ + k * h) h), x_k)` on `N` from `x_0 = x₀`. -/
@[expose] def automorphicStateRollout (Ω : ℝ → ℝ → R) (t₀ h : ℝ) {N : Type*}
    (act : Rˣ → N → N) (x₀ : N) : ℕ → N :=
  NumericalAnalysis.lieGroupActionRollout Ω t₀ h act x₀

theorem automorphicStateRollout_def (Ω : ℝ → ℝ → R) (t₀ h : ℝ) {N : Type*}
    (act : Rˣ → N → N) (x₀ : N) :
    automorphicStateRollout Ω t₀ h act x₀ =
      NumericalAnalysis.lieGroupActionRollout Ω t₀ h act x₀ := rfl

@[simp]
theorem automorphicStateRollout_zero (Ω : ℝ → ℝ → R) (t₀ h : ℝ) {N : Type*}
    (act : Rˣ → N → N) (x₀ : N) :
    automorphicStateRollout Ω t₀ h act x₀ 0 = x₀ := rfl

@[simp]
theorem automorphicStateRollout_succ (Ω : ℝ → ℝ → R) (t₀ h : ℝ) {N : Type*}
    (act : Rˣ → N → N) (x₀ : N) (k : ℕ) :
    automorphicStateRollout Ω t₀ h act x₀ (k + 1) =
      act (TauCeti.expUnit (Ω (t₀ + k * h) h)) (automorphicStateRollout Ω t₀ h act x₀ k) := rfl

/-- **Fundamental Orbit-Action Identity**: under a left `Rˣ`-action `[MulAction Rˣ N]`, the
repaired incremental rollout satisfies `x_k = Y_k • x_0` for every step `k`. -/
theorem automorphicStateRollout_eq_smul {N : Type*} [MulAction Rˣ N]
    (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (x₀ : N) (k : ℕ) :
    automorphicStateRollout Ω t₀ h (· • ·) x₀ k =
      (automorphicGroupRollout Ω t₀ h 1 k) • x₀ :=
  NumericalAnalysis.lieGroupActionRollout_eq_smul Ω t₀ h x₀ k

/-- **Lie Group, Orbit/Manifold, and First-Integral Permanence (`§4`)**:
for any closed subgroup `K ≤ Rˣ` (`[FiniteDimensional ℝ R]`), left `Rˣ`-action on `N`, and
increments `Ω (t₀ + k * h) h` in `lieSubalgebraOfSubgroup K`:
1. `Y_k ∈ K` for all `k ≤ M` (Lie group permanence);
2. `x_k ∈ K • x_0` for all `k ≤ M` (orbit / manifold permanence);
3. `I(x_k) = I(x_0)` for every `K`-invariant functional `I : N → Z` (invariant preservation). -/
theorem automorphicLieSystem_permanence [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {N Z : Type*} [MulAction Rˣ N] {x₀ : N} (I : N → Z) (hI : ∀ g ∈ K, I (g • x₀) = I x₀)
    {Ω : ℝ → ℝ → R} {t₀ h : ℝ} {M : ℕ}
    (hΩ : ∀ k < M,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (Ω (t₀ + k * h) h) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K) :
    ∀ k ≤ M,
      automorphicGroupRollout Ω t₀ h 1 k ∈ K ∧
        (∃ g ∈ K, automorphicStateRollout Ω t₀ h (· • ·) x₀ k = g • x₀) ∧
        I (automorphicStateRollout Ω t₀ h (· • ·) x₀ k) = I x₀ := by
  intro k hk
  have hgroup := generalLieGroupMethod_permanence hK K.one_mem hΩ k hk
  have hinv := NumericalAnalysis.lieGroupActionRollout_invariant hK I hI hΩ k hk
  exact ⟨hgroup, hinv.1, hinv.2⟩

omit [CompleteSpace R] in
/-- **Automorphic Matrix Generator Closure**: if `A(t) = ∑ α, b α t • M α` where every generator
`M α` lies in a Lie subalgebra `g ≤ R`, then `A(t) ∈ g` for all `t`. -/
theorem automorphicGenerator_mem_lieSubalgebra {ι : Type*} (s : Finset ι)
    (b : ι → ℝ → ℝ) (M : ι → R) (g : LieSubalgebra ℝ R) (hM : ∀ α ∈ s, M α ∈ g) (t : ℝ) :
    (∑ α ∈ s, b α t • M α) ∈ g :=
  g.toSubmodule.sum_mem fun α hα ↦ g.smul_mem (b α t) (hM α hα)

private lemma coe_automorphicGroupRollout_magnus2 (A : ℝ → R) (t₀ h : ℝ) :
    ∀ k : ℕ,
      ((automorphicGroupRollout (NumericalAnalysis.magnus2Gen A) t₀ h 1 k : Rˣ) : R) =
        NumericalAnalysis.magnus2Rollout A t₀ h 1 k
  | 0 => rfl
  | k + 1 => by
    rw [automorphicGroupRollout_succ, Units.val_mul, TauCeti.expUnit_coe,
      coe_automorphicGroupRollout_magnus2 A t₀ h k, NumericalAnalysis.magnus2Rollout_succ,
      NumericalAnalysis.magnus2Step_apply, NumericalAnalysis.magnus2Gen_apply]

private lemma coe_automorphicGroupRollout_magnus4 (A A' A'' : ℝ → R) (t₀ h : ℝ) :
    ∀ k : ℕ,
      ((automorphicGroupRollout (NumericalAnalysis.magnus4Gen A A' A'') t₀ h 1 k : Rˣ) : R) =
        NumericalAnalysis.magnus4Rollout A A' A'' t₀ h 1 k
  | 0 => rfl
  | k + 1 => by
    rw [automorphicGroupRollout_succ, Units.val_mul, TauCeti.expUnit_coe,
      coe_automorphicGroupRollout_magnus4 A A' A'' t₀ h k, NumericalAnalysis.magnus4Rollout_succ,
      NumericalAnalysis.magnus4Step_apply]

private lemma coe_automorphicGroupRollout_rkmk {s : ℕ}
    (T : ButcherTableau s) (j : ℕ) (A : ℝ → R) (t₀ h : ℝ) :
    ∀ k : ℕ,
      ((automorphicGroupRollout (T.rkmkExplicitInc j A) t₀ h 1 k : Rˣ) : R) =
        T.rkmkExplicitRollout j A t₀ h 1 k
  | 0 => rfl
  | k + 1 => by
    rw [automorphicGroupRollout_succ, Units.val_mul, TauCeti.expUnit_coe,
      coe_automorphicGroupRollout_rkmk T j A t₀ h k,
      ButcherTableau.rkmkExplicitRollout_succ,
      ButcherTableau.rkmkExplicitStep_apply]

/-- **Lipschitz Orbit-Transfer Bound on Target Manifold `N`**:
if the orbit map `g ↦ g • x₀` is `L`-Lipschitz with respect to the algebra norm on a subset
`S ⊆ Rˣ` containing both the numerical unit `Y_k` and the exact propagator unit `Y(k * h)`, then
`dist (x_k) (Y(k * h) • x₀) ≤ L * ‖(Y_k : R) - (Y(k * h) : R)‖`. -/
theorem automorphicStateRollout_dist_le {N : Type*} [PseudoMetricSpace N] [MulAction Rˣ N]
    {x₀ : N} {S : Set Rˣ} {L : ℝ}
    (hLip : ∀ g₁ ∈ S, ∀ g₂ ∈ S, dist (g₁ • x₀) (g₂ • x₀) ≤ L * ‖(g₁ : R) - (g₂ : R)‖)
    (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (YExact : ℝ → Rˣ) (k : ℕ)
    (hNumS : automorphicGroupRollout Ω t₀ h 1 k ∈ S)
    (hExS : YExact (gridTime t₀ h k) ∈ S) :
    dist (automorphicStateRollout Ω t₀ h (· • ·) x₀ k) (YExact (gridTime t₀ h k) • x₀) ≤
      L * ‖(automorphicGroupRollout Ω t₀ h 1 k : R) - (YExact (gridTime t₀ h k) : R)‖ := by
  rw [automorphicStateRollout_eq_smul]
  exact hLip _ hNumS _ hExS

/-- **Manifold Convergence of Automorphic Magnus 2 (`O(h^2)`)**:
when `g ↦ g • x₀` is `L`-Lipschitz (`0 ≤ L`) on `S ⊆ Rˣ` along the rollout and exact trajectory
`x(t) = Y(t) • x₀`, the state-space iterates `x_k` converge to `x(k * h)` at order `O(h^2)`. -/
theorem automorphic_magnus2_manifold_convergence {N : Type*} [PseudoMetricSpace N] [MulAction Rˣ N]
    {x₀ : N} {S : Set Rˣ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ g₁ ∈ S, ∀ g₂ ∈ S, dist (g₁ • x₀) (g₂ • x₀) ≤ L * ‖(g₁ : R) - (g₂ : R)‖)
    {A A' A'' : ℝ → R} {T h M₀ M₁ M₂ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA''_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀)
    (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂)
    (hbound : h * M₀ < 1 / 2)
    (YExact : ℝ → Rˣ) (hYExact : ∀ t ∈ Icc 0 T, (YExact t : R) = LieGroup.dysonSeries A t)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T)
    (hNumS : automorphicGroupRollout (NumericalAnalysis.magnus2Gen A) 0 h 1 k ∈ S)
    (hExS : YExact (gridTime 0 h k) ∈ S) :
    dist (automorphicStateRollout (NumericalAnalysis.magnus2Gen A) 0 h (· • ·) x₀ k)
        (YExact (gridTime 0 h k) • x₀) ≤
      L * (‖(1 : R)‖ * Real.exp (T * M₀) *
        (Real.exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3)) * T * h ^ 2) := by
  have hk_mem : gridTime 0 h k ∈ Icc 0 T := by
    rw [gridTime, zero_add]
    exact ⟨mul_nonneg (Nat.cast_nonneg k) hh, hkT⟩
  refine (automorphicStateRollout_dist_le hLip (NumericalAnalysis.magnus2Gen A) 0 h YExact k
    hNumS hExS).trans ?_
  rw [coe_automorphicGroupRollout_magnus2, hYExact _ hk_mem, gridTime, zero_add]
  exact mul_le_mul_of_nonneg_left
    (NumericalAnalysis.norm_magnus2Rollout_sub_dysonSeries_le
      hh hA_cont hA' hA''_deriv hM₀ hM₁ hM₂ hbound hkT) hL

/-- **Manifold Convergence of Automorphic Magnus 4 (`O(h^4)`)**:
when `g ↦ g • x₀` is `L`-Lipschitz (`0 ≤ L`) on `S ⊆ Rˣ` along the rollout and exact trajectory
`x(t) = Y(t) • x₀`, the state-space iterates `x_k` converge to `x(k * h)` at order `O(h^4)`. -/
theorem automorphic_magnus4_manifold_convergence {N : Type*} [PseudoMetricSpace N] [MulAction Rˣ N]
    {x₀ : N} {S : Set Rˣ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ g₁ ∈ S, ∀ g₂ ∈ S, dist (g₁ • x₀) (g₂ • x₀) ≤ L * ‖(g₁ : R) - (g₂ : R)‖)
    {A A' A'' A''' A'''' : ℝ → R} {T h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA'' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hA''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A'' (A''' s) (Icc 0 T) s)
    (hA'''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A''' (A'''' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂) (hM₃ : ∀ s ∈ Icc 0 T, ‖A''' s‖ ≤ M₃)
    (hM₄ : ∀ s ∈ Icc 0 T, ‖A'''' s‖ ≤ M₄)
    (hbound : h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) < 1)
    (YExact : ℝ → Rˣ) (hYExact : ∀ t ∈ Icc 0 T, (YExact t : R) = LieGroup.dysonSeries A t)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T)
    (hNumS : automorphicGroupRollout (NumericalAnalysis.magnus4Gen A A' A'') 0 h 1 k ∈ S)
    (hExS : YExact (gridTime 0 h k) ∈ S) :
    let C_loc : ℝ := Real.exp 1 *
      (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
        5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5)
    dist (automorphicStateRollout (NumericalAnalysis.magnus4Gen A A' A'') 0 h (· • ·) x₀ k)
        (YExact (gridTime 0 h k) • x₀) ≤
      L * (‖(1 : R)‖ * Real.exp (T * (M₀ + 1)) * C_loc * T * h ^ 4) := by
  intro C_loc
  have hk_mem : gridTime 0 h k ∈ Icc 0 T := by
    rw [gridTime, zero_add]
    exact ⟨mul_nonneg (Nat.cast_nonneg k) hh, hkT⟩
  refine (automorphicStateRollout_dist_le hLip
    (NumericalAnalysis.magnus4Gen A A' A'') 0 h YExact k hNumS hExS).trans ?_
  rw [coe_automorphicGroupRollout_magnus4, hYExact _ hk_mem, gridTime, zero_add]
  exact mul_le_mul_of_nonneg_left
    (NumericalAnalysis.norm_magnus4Rollout_sub_dysonSeries_le
      hh hA_cont hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ hbound hkT) hL

/-- **Manifold Convergence of Automorphic RKMK4 (`O(h^4)`)**:
when `g ↦ g • x₀` is `L`-Lipschitz (`0 ≤ L`) on `S ⊆ Rˣ` along the rollout and exact trajectory
`x(t) = Y(t) • x₀`, the state-space iterates `x_k` converge to `x(k * h)` at order `O(h^4)`. -/
theorem automorphic_rkmk4_manifold_convergence {N : Type*} [PseudoMetricSpace N] [MulAction Rˣ N]
    {x₀ : N} {S : Set Rˣ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ g₁ ∈ S, ∀ g₂ ∈ S, dist (g₁ • x₀) (g₂ • x₀) ≤ L * ‖(g₁ : R) - (g₂ : R)‖)
    {A A' A'' A''' A'''' : ℝ → R} {T_end h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * (6 * M₀) < 1 / 2)
    (YExact : ℝ → Rˣ) (hYExact : ∀ t ∈ Icc 0 T_end, (YExact t : R) = LieGroup.dysonSeries A t)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end)
    (hNumS : automorphicGroupRollout
      (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 A) 0 h 1 k ∈ S)
    (hExS : YExact (gridTime 0 h k) ∈ S) :
    let C_loc : ℝ := Real.exp 1 *
      (ButcherTableau.rkmkOrderFourIncConst 1 1 M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5))
    dist (automorphicStateRollout
          (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 A) 0 h (· • ·) x₀ k)
        (YExact (gridTime 0 h k) • x₀) ≤
      L * (‖(1 : R)‖ * Real.exp (T_end * (2 * M₀)) * C_loc * T_end * h ^ 4) := by
  intro C_loc
  have hk_mem : gridTime 0 h k ∈ Icc 0 T_end := by
    rw [gridTime, zero_add]
    exact ⟨mul_nonneg (Nat.cast_nonneg k) hh, hkT⟩
  refine (automorphicStateRollout_dist_le hLip
    (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 A) 0 h YExact k hNumS hExS).trans ?_
  rw [coe_automorphicGroupRollout_rkmk, hYExact _ hk_mem, gridTime, zero_add]
  exact mul_le_mul_of_nonneg_left
    (NumericalAnalysis.norm_rkmkExplicitRollout_classicalRK4_sub_dysonSeries_le
      hh hA_cont hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ hbound hkT) hL

end AutomorphicLieSystemIntegrators

end

end Papers.arxiv_2308_00820
