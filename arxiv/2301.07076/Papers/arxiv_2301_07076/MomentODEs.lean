module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Mikhail V. Inyakin,
   "Properties of moments of density for nonlocal mean field game equations with a quadratic cost
   function", arXiv:2301.07076, https://arxiv.org/abs/2301.07076. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2301.07076/README.md.
-/

public import Papers.arxiv_2301_07076.Defs

/-!
# Moment ODEs and Boundary Value Problems for Nonlocal Mean Field Games

Formalization of Section 6 (together with condition `\eqref{A_int}` from Section 2) of
Olga S. Rozanova and Mikhail V. Inyakin, *Properties of moments of density for nonlocal mean field
game equations with a quadratic cost function* (`arXiv:2301.07076`,
`main.tex`).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Integrability and bounded-exponent condition (`\eqref{A_int}`)**:
  `IsBoundedRiccatiCond`, `isBoundedRiccatiCond_def`, `isBoundedRiccatiCond_iff`,
  `continuousOn_riccatiExponent_zero`, `riccatiExponent_eq_sub`,
  `continuousOn_riccatiExponent_right`, `intervalIntegrable_exp_two_mul_riccatiExponent_smul`,
  `intervalIntegrable_exp_four_mul_riccatiExponent`, `isBoundedRiccatiCond_of_continuousOn`,
  `isBoundedRiccatiCond_of_isQuadAnsatzODERepairedOn`.
- **First derivatives and positivity of moments**:
  `hasDerivWithinAt_riccatiExponent_zero`, `fundMean_eq_smul_integral`, `fundVar_eq_mul_integral`,
  `hasDerivWithinAt_fundMean`, `hasDerivWithinAt_solMean`, `hasDerivWithinAt_fundVar`,
  `hasDerivWithinAt_solVar`, `fundVar_nonneg`, `fundVar_pos`, `solVar_nonneg`,
  `solVar_pos_of_pos`, `solVar_pos_of_nonneg_Ioc`.
- **Moment boundary value problems (`\label{EE}`, `\label{Var}`)**:
  `IsMeanBVPSolOn`, `isMeanBVPSolOn_def`, `isMeanBVPSolOn_iff`, `IsMeanBVPSolOn.mono`,
  `IsVarBVPClearedSolOn`, `isVarBVPClearedSolOn_def`, `isVarBVPClearedSolOn_iff`,
  `IsVarBVPClearedSolOn.mono`, `IsVarBVPDivSolOn`, `isVarBVPDivSolOn_def`,
  `isVarBVPDivSolOn_iff`, `IsVarBVPDivSolOn.mono`, `IsVarBVPDivSolOn.to_cleared`,
  `IsVarBVPClearedSolOn.to_div`, `solMean_satisfies_meanODE`,
  `solVar_satisfies_varODE_cleared`, `solVar_satisfies_varODE_div_at`,
  `solVar_satisfies_varODE_div`, `solVar_satisfies_varODE_div_of_pos`,
  `solVar_satisfies_varODE_div_Ioc`, `literalMean_zero_eq_solMean`,
  `literalMean_zero_satisfies_meanODE`, `literalVar_one_zero_eq_solVar`,
  `literalVar_one_zero_satisfies_varODE_cleared`,
  `literalVar_one_zero_satisfies_varODE_div_Ioc`.
- **Source erratum counterexamples and non-vacuity witness**:
  `not_meanODE_literalMean_const_one`, `not_varODE_literalVar_nonconst_A`,
  `exists_joint_moment_ode_witness_finTwo`.

## Source correspondence

- `main.tex` (compiled text, lines 200–203, 254–263, 311–328):
  - `\eqref{A_int}` (lines 200–203): `IsBoundedRiccatiCond`,
    `isBoundedRiccatiCond_of_continuousOn`, `isBoundedRiccatiCond_of_isQuadAnsatzODERepairedOn`.
  - `\label{EE}`, `\label{Var}` (lines 311–328): `IsMeanBVPSolOn`, `IsVarBVPClearedSolOn`,
    `IsVarBVPDivSolOn`, `solMean_satisfies_meanODE`, `solVar_satisfies_varODE_cleared`,
    `solVar_satisfies_varODE_div`, `solVar_satisfies_varODE_div_of_pos`,
    `solVar_satisfies_varODE_div_Ioc` (where the polynomial-cleared equation `IsVarBVPClearedSolOn`
    holds on all of `[0, T]` including `V₀ = 0`, and the quotient equation `IsVarBVPDivSolOn` holds
    wherever `V(t) ≠ 0`).
  - Literal specialization (`n = 1, E₀ = 0, V₀ = 0`):
    `literalMean_zero_satisfies_meanODE`, `literalVar_one_zero_satisfies_varODE_cleared`,
    `literalVar_one_zero_satisfies_varODE_div_Ioc`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Condition `\eqref{A_int}` and primitive properties of `riccatiExponent` -/

section BoundedRiccatiCondition

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Set.Icc a b) t := by
  have hint : IntervalIntegrable g volume a t :=
    (hg.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
  have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

/-- Integrability and bounded-exponent condition for `(A, B)` on `[0, T]`: `A` is
interval-integrable on `[0, T]` (so `riccatiExponent A T 0` and
`Real.exp (2 * riccatiExponent A T 0)` are well-defined without Bochner zero-totalization), and
`η ↦ Real.exp (2 * riccatiExponent A T η) • B η` is interval-integrable on `[0, T]`. -/
def IsBoundedRiccatiCond {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (T : ℝ) : Prop :=
  IntervalIntegrable A volume 0 T ∧
    IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A T η) • B η) volume 0 T

/-- Definitional unfolding of `IsBoundedRiccatiCond`. -/
theorem isBoundedRiccatiCond_def {n : ℕ} (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n))
    (T : ℝ) :
    IsBoundedRiccatiCond A B T =
      (IntervalIntegrable A volume 0 T ∧
        IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A T η) • B η) volume 0 T) :=
  rfl

/-- Characterization of `IsBoundedRiccatiCond`. -/
@[simp, grind =]
theorem isBoundedRiccatiCond_iff {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} :
    IsBoundedRiccatiCond A B T ↔
      IntervalIntegrable A volume 0 T ∧
        IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A T η) • B η) volume 0 T :=
  Iff.rfl

/-- On `[0, T]`, if `A` is continuous then `s ↦ riccatiExponent A s 0` has derivative `A t` within
`[0, T]` at every `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_riccatiExponent_zero {A : ℝ → ℝ} {T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ riccatiExponent A s 0) (A t) (Set.Icc 0 T) t := by
  have hfn : (fun s ↦ riccatiExponent A s 0) = fun s ↦ ∫ τ in (0 : ℝ)..s, A τ :=
    funext fun s ↦ riccatiExponent_apply A s 0
  rw [hfn]
  exact hasDerivWithinAt_integral_of_continuousOn_Icc hA ht

/-- Continuity of `t ↦ riccatiExponent A t 0` on `[0, T]` when `A` is continuous on `[0, T]`. -/
theorem continuousOn_riccatiExponent_zero {A : ℝ → ℝ} {T : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ riccatiExponent A t 0) (Set.Icc 0 T) :=
  fun _ ht ↦ (hasDerivWithinAt_riccatiExponent_zero hA ht).continuousWithinAt

/-- Additive splitting `riccatiExponent A t η = riccatiExponent A t 0 - riccatiExponent A η 0`
for `t, η ∈ [0, T]` when `A` is continuous on `[0, T]`. -/
theorem riccatiExponent_eq_sub {A : ℝ → ℝ} {T t η : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) (hη : η ∈ Set.Icc 0 T) :
    riccatiExponent A t η = riccatiExponent A t 0 - riccatiExponent A η 0 := by
  have hIt : IntervalIntegrable A volume 0 t :=
    (hA.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hIη : IntervalIntegrable A volume 0 η :=
    (hA.mono (by rw [Set.uIcc_of_le hη.1]; exact Set.Icc_subset_Icc_right hη.2)).intervalIntegrable
  simpa only [riccatiExponent_apply] using
    (intervalIntegral.integral_interval_sub_left hIt hIη).symm

/-- Continuity of `η ↦ riccatiExponent A t η` on `[0, T]` when `A` is continuous on `[0, T]` and
`t ∈ [0, T]`. -/
theorem continuousOn_riccatiExponent_right {A : ℝ → ℝ} {T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun η ↦ riccatiExponent A t η) (Set.Icc 0 T) := by
  have hcont : ContinuousOn (fun η ↦ riccatiExponent A t 0 - riccatiExponent A η 0) (Set.Icc 0 T) :=
    continuousOn_const.sub (continuousOn_riccatiExponent_zero hA)
  exact hcont.congr fun η hη ↦ riccatiExponent_eq_sub hA ht hη

/-- Interval integrability of `η ↦ exp (2 * riccatiExponent A T η) • B η` on `[0, T]` when
`0 ≤ T` and `A, B` are continuous on `[0, T]`. -/
theorem intervalIntegrable_exp_two_mul_riccatiExponent_smul {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T)) :
    IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A T η) • B η) volume 0 T := by
  have hR : ContinuousOn (fun η ↦ riccatiExponent A T η) (Set.Icc 0 T) :=
    continuousOn_riccatiExponent_right hA ⟨hT, le_rfl⟩
  have hcont : ContinuousOn (fun η ↦ Real.exp (2 * riccatiExponent A T η) • B η) (Set.Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hR)).smul hB
  exact hcont.intervalIntegrable_of_Icc hT

/-- Interval integrability of `η ↦ exp (4 * riccatiExponent A t η)` on `[0, t]` when `A` is
continuous on `[0, T]` and `t ∈ [0, T]`. -/
theorem intervalIntegrable_exp_four_mul_riccatiExponent {A : ℝ → ℝ} {T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun η ↦ Real.exp (4 * riccatiExponent A t η)) volume 0 t := by
  have hR : ContinuousOn (fun η ↦ riccatiExponent A t η) (Set.Icc 0 T) :=
    continuousOn_riccatiExponent_right hA ht
  have hcont : ContinuousOn (fun η ↦ Real.exp (4 * riccatiExponent A t η)) (Set.Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hR)).mono
      (Set.Icc_subset_Icc_right ht.2)
  exact hcont.intervalIntegrable_of_Icc ht.1

/-- Whenever `0 ≤ T` and `A, B` are continuous on `[0, T]`, `(A, B)` satisfies
`IsBoundedRiccatiCond A B T`. -/
theorem isBoundedRiccatiCond_of_continuousOn {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T)) :
    IsBoundedRiccatiCond A B T :=
  ⟨hA.intervalIntegrable_of_Icc hT,
    intervalIntegrable_exp_two_mul_riccatiExponent_smul hT hA hB⟩

/-- Any solution `(A, B, C)` of `IsQuadAnsatzODERepairedOn` on `[0, T]` with `0 ≤ T` satisfies
`IsBoundedRiccatiCond A B T`. -/
theorem isBoundedRiccatiCond_of_isQuadAnsatzODERepairedOn {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (hT : 0 ≤ T) (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsBoundedRiccatiCond A B T := by
  obtain ⟨hA_ric, hB_deriv, _, _⟩ := (isQuadAnsatzODERepairedOn_iff.mp hAB)
  exact isBoundedRiccatiCond_of_continuousOn hT hA_ric.continuousOn
    fun t ht ↦ (hB_deriv t ht).continuousWithinAt

end BoundedRiccatiCondition

/-! ### 2. First derivatives and positivity of `fundMean`, `fundVar`, `solMean`, `solVar` -/

section FirstDerivativesAndPositivity

/-- Factorization of `fundMean` on `[0, T]` by splitting `riccatiExponent A t η`:
`fundMean A B p lam t = exp (2 * riccatiExponent A t 0) • ∫ η in 0..t, ...`. -/
theorem fundMean_eq_smul_integral {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {lam T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    fundMean A B p lam t =
      Real.exp (2 * riccatiExponent A t 0) •
        ∫ η in (0 : ℝ)..t,
          Real.exp (-2 * riccatiExponent A η 0) • (B η + lam • jumpFirstMoment p) := by
  rw [fundMean_apply, ← intervalIntegral.integral_smul (Real.exp (2 * riccatiExponent A t 0))]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hη
  have hη_mem : η ∈ Set.Icc 0 T := ⟨hη.1, hη.2.trans ht.2⟩
  rw [riccatiExponent_eq_sub hA ht hη_mem, mul_sub, sub_eq_add_neg, Real.exp_add,
    show -(2 * riccatiExponent A η 0) = -2 * riccatiExponent A η 0 by ring, mul_smul]

/-- Factorization of `fundVar` on `[0, T]` by splitting `riccatiExponent A t η`:
`fundVar A p δ lam t = K_n * (exp (4 * riccatiExponent A t 0) * ∫ η in 0..t, ...)`. -/
theorem fundVar_eq_mul_integral {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T t : ℝ} (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    fundVar A p δ lam t =
      ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) *
        (Real.exp (4 * riccatiExponent A t 0) *
          ∫ η in (0 : ℝ)..t, Real.exp (-4 * riccatiExponent A η 0)) := by
  rw [fundVar_apply, ← intervalIntegral.integral_const_mul (Real.exp (4 * riccatiExponent A t 0))]
  congr 1
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hη
  have hη_mem : η ∈ Set.Icc 0 T := ⟨hη.1, hη.2.trans ht.2⟩
  rw [riccatiExponent_eq_sub hA ht hη_mem, mul_sub, sub_eq_add_neg, Real.exp_add,
    show -(4 * riccatiExponent A η 0) = -4 * riccatiExponent A η 0 by ring]

/-- First derivative of `fundMean` within `[0, T]` when `A, B` are continuous on `[0, T]`:
`(fundMean A B p lam)'(t) = B(t) + λ M₁ + 2 A(t) • fundMean A B p lam t`. -/
theorem hasDerivWithinAt_fundMean {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {lam T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fundMean A B p lam)
      (B t + lam • jumpFirstMoment p + (2 * A t) • fundMean A B p lam t)
      (Set.Icc 0 T) t := by
  set α : ℝ → ℝ := fun s ↦ riccatiExponent A s 0
  set g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun η ↦ Real.exp (-2 * α η) • (B η + lam • jumpFirstMoment p)
  set G : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ ∫ η in (0 : ℝ)..s, g η
  have hα_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt α (A s) (Set.Icc 0 T) s :=
    fun s hs ↦ hasDerivWithinAt_riccatiExponent_zero hA hs
  have hα_cont : ContinuousOn α (Set.Icc 0 T) := continuousOn_riccatiExponent_zero hA
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα_cont)).smul
      (hB.add continuousOn_const)
  have hG_deriv : HasDerivWithinAt G (g t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_integral_of_continuousOn_Icc hg_cont ht
  have hexp_deriv : HasDerivWithinAt (fun s ↦ Real.exp (2 * α s))
      (Real.exp (2 * α t) * (2 * A t)) (Set.Icc 0 T) t :=
    ((hα_deriv t ht).const_mul 2).exp
  have hprod : HasDerivWithinAt (fun s ↦ Real.exp (2 * α s) • G s)
      (Real.exp (2 * α t) • g t + (Real.exp (2 * α t) * (2 * A t)) • G t) (Set.Icc 0 T) t :=
    hexp_deriv.fun_smul hG_deriv
  have hcongr : Set.EqOn (fundMean A B p lam) (fun s ↦ Real.exp (2 * α s) • G s) (Set.Icc 0 T) :=
    fun s hs ↦ fundMean_eq_smul_integral hA hs
  refine (hprod.congr (fun s hs ↦ hcongr hs) (hcongr ht)).congr_deriv ?_
  have hcancel : Real.exp (2 * α t) • g t = B t + lam • jumpFirstMoment p := by
    simp only [g, smul_smul, ← Real.exp_add]
    rw [show 2 * α t + -2 * α t = 0 by ring, Real.exp_zero, one_smul]
  rw [hcancel, fundMean_eq_smul_integral hA ht, mul_comm (Real.exp (2 * α t)) (2 * A t), mul_smul]

/-- First derivative of `solMean` within `[0, T]` when `A, B` are continuous on `[0, T]`:
`(solMean A B p lam E₀)'(t) = B(t) + λ M₁ + 2 A(t) • solMean A B p lam E₀ t`. -/
theorem hasDerivWithinAt_solMean {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} {E₀ : EuclideanSpace ℝ (Fin n)} {T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (solMean A B p lam E₀)
      (B t + lam • jumpFirstMoment p + (2 * A t) • solMean A B p lam E₀ t)
      (Set.Icc 0 T) t := by
  have hfund := hasDerivWithinAt_fundMean (p := p) (lam := lam) hA hB ht
  have hexp : HasDerivWithinAt (fun s ↦ Real.exp (2 * riccatiExponent A s 0) • E₀)
      ((Real.exp (2 * riccatiExponent A t 0) * (2 * A t)) • E₀) (Set.Icc 0 T) t :=
    (((hasDerivWithinAt_riccatiExponent_zero hA ht).const_mul 2).exp).smul_const E₀
  have hfn : solMean A B p lam E₀ =
      fun s ↦ fundMean A B p lam s + Real.exp (2 * riccatiExponent A s 0) • E₀ :=
    funext fun s ↦ solMean_apply A B p lam E₀ s
  refine ((hfund.add hexp).congr (fun s _ ↦ congrFun hfn s) (congrFun hfn t)).congr_deriv ?_
  rw [solMean_apply, smul_add, mul_comm (Real.exp (2 * riccatiExponent A t 0)) (2 * A t),
    mul_smul, add_assoc]
  module

/-- First derivative of `fundVar` within `[0, T]` when `A` is continuous on `[0, T]`:
`(fundVar A p δ lam)'(t) = (n δ² + λ M₂) + 4 A(t) * fundVar A p δ lam t`. -/
theorem hasDerivWithinAt_fundVar {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T t : ℝ} (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fundVar A p δ lam)
      (((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) + 4 * A t * fundVar A p δ lam t)
      (Set.Icc 0 T) t := by
  set α : ℝ → ℝ := fun s ↦ riccatiExponent A s 0
  set K : ℝ := (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p
  set G : ℝ → ℝ := fun s ↦ ∫ η in (0 : ℝ)..s, Real.exp (-4 * α η)
  have hα_deriv : HasDerivWithinAt α (A t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_riccatiExponent_zero hA ht
  have hα_cont : ContinuousOn α (Set.Icc 0 T) := continuousOn_riccatiExponent_zero hA
  have hg_cont : ContinuousOn (fun η ↦ Real.exp (-4 * α η)) (Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα_cont)
  have hG_deriv : HasDerivWithinAt G (Real.exp (-4 * α t)) (Set.Icc 0 T) t :=
    hasDerivWithinAt_integral_of_continuousOn_Icc hg_cont ht
  have hexp_deriv : HasDerivWithinAt (fun s ↦ Real.exp (4 * α s))
      (Real.exp (4 * α t) * (4 * A t)) (Set.Icc 0 T) t :=
    (hα_deriv.const_mul 4).exp
  have hprod := (hexp_deriv.fun_mul hG_deriv).const_mul K
  have hcongr : Set.EqOn (fundVar A p δ lam) (fun s ↦ K * (Real.exp (4 * α s) * G s))
      (Set.Icc 0 T) :=
    fun s hs ↦ fundVar_eq_mul_integral hA hs
  refine (hprod.congr (fun s hs ↦ hcongr hs) (hcongr ht)).congr_deriv ?_
  have hcancel : Real.exp (4 * α t) * Real.exp (-4 * α t) = 1 := by
    rw [← Real.exp_add, show 4 * α t + -4 * α t = 0 by ring, Real.exp_zero]
  rw [mul_add, hcancel, mul_one, fundVar_eq_mul_integral hA ht]
  ring

/-- First derivative of `solVar` within `[0, T]` when `A` is continuous on `[0, T]`:
`(solVar A p δ lam V₀)'(t) = (n δ² + λ M₂) + 4 A(t) * solVar A p δ lam V₀ t`. -/
theorem hasDerivWithinAt_solVar {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam V₀ T t : ℝ} (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (solVar A p δ lam V₀)
      (((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) + 4 * A t * solVar A p δ lam V₀ t)
      (Set.Icc 0 T) t := by
  have hfund := hasDerivWithinAt_fundVar (n := n) (p := p) (δ := δ) (lam := lam) hA ht
  have hexp : HasDerivWithinAt (fun s ↦ Real.exp (4 * riccatiExponent A s 0) * V₀)
      ((Real.exp (4 * riccatiExponent A t 0) * (4 * A t)) * V₀) (Set.Icc 0 T) t :=
    (((hasDerivWithinAt_riccatiExponent_zero hA ht).const_mul 4).exp).mul_const V₀
  have hfn : solVar A p δ lam V₀ =
      fun s ↦ fundVar A p δ lam s + Real.exp (4 * riccatiExponent A s 0) * V₀ :=
    funext fun s ↦ solVar_apply A p δ lam V₀ s
  refine ((hfund.add hexp).congr (fun s _ ↦ congrFun hfn s) (congrFun hfn t)).congr_deriv ?_
  rw [solVar_apply]
  ring

/-- Nonnegativity of `fundVar A p δ lam t` for `0 ≤ t` whenever `0 ≤ n * δ ^ 2 + lam * M₂`. -/
theorem fundVar_nonneg {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam t : ℝ} (hK : 0 ≤ (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) (ht : 0 ≤ t) :
    0 ≤ fundVar A p δ lam t := by
  rw [fundVar_apply]
  exact mul_nonneg hK (intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le)

/-- Strict positivity of `fundVar A p δ lam t` for `t ∈ (0, T]` when `A` is continuous on
`[0, T]` and `0 < n * δ ^ 2 + lam * M₂`. -/
theorem fundVar_pos {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T t : ℝ} (hA : ContinuousOn A (Set.Icc 0 T))
    (hK : 0 < (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) (ht : t ∈ Set.Ioc 0 T) :
    0 < fundVar A p δ lam t := by
  rw [fundVar_apply]
  refine mul_pos hK (intervalIntegral.intervalIntegral_pos_of_pos ?_ (fun _ ↦ Real.exp_pos _) ht.1)
  exact intervalIntegrable_exp_four_mul_riccatiExponent hA ⟨ht.1.le, ht.2⟩

/-- Nonnegativity of `solVar A p δ lam V₀ t` for `0 ≤ t` when `0 ≤ n * δ ^ 2 + lam * M₂` and
`0 ≤ V₀`. -/
theorem solVar_nonneg {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam V₀ t : ℝ} (hK : 0 ≤ (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p)
    (hV₀ : 0 ≤ V₀) (ht : 0 ≤ t) :
    0 ≤ solVar A p δ lam V₀ t := by
  rw [solVar_apply]
  exact add_nonneg (fundVar_nonneg hK ht) (mul_nonneg (Real.exp_pos _).le hV₀)

/-- Strict positivity of `solVar A p δ lam V₀ t` on all of `[0, T]` when `0 < V₀` and
`0 ≤ n * δ ^ 2 + lam * M₂`. -/
theorem solVar_pos_of_pos {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam V₀ T t : ℝ} (hK : 0 ≤ (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p)
    (hV₀ : 0 < V₀) (ht : t ∈ Set.Icc 0 T) :
    0 < solVar A p δ lam V₀ t := by
  rw [solVar_apply]
  exact add_pos_of_nonneg_of_pos (fundVar_nonneg hK ht.1) (mul_pos (Real.exp_pos _) hV₀)

/-- Strict positivity of `solVar A p δ lam V₀ t` on `(0, T]` when `A` is continuous on `[0, T]`,
`0 ≤ V₀`, and `0 < n * δ ^ 2 + lam * M₂`. -/
theorem solVar_pos_of_nonneg_Ioc {n : ℕ} {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam V₀ T t : ℝ} (hA : ContinuousOn A (Set.Icc 0 T))
    (hK : 0 < (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) (hV₀ : 0 ≤ V₀) (ht : t ∈ Set.Ioc 0 T) :
    0 < solVar A p δ lam V₀ t := by
  rw [solVar_apply]
  exact add_pos_of_pos_of_nonneg (fundVar_pos hA hK ht) (mul_nonneg (Real.exp_pos _).le hV₀)

end FirstDerivativesAndPositivity

/-! ### 3. Theorem 2: Second-order boundary value problems `\label{EE}` and `\label{Var}` -/

section Theorem2MomentODEs

/-- Boundary value problem solution predicate for the second-order mean ODE
`E''(t) + 2 a(t) E(t) = -b(t)` within `I`, with `E 0 = E₀` if `0 ∈ I` and `E T = ET` if
`T ∈ I`. -/
def IsMeanBVPSolOn {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n))
    (E₀ ET : EuclideanSpace ℝ (Fin n)) (T : ℝ) (I : Set ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ E' : ℝ → EuclideanSpace ℝ (Fin n),
    ∀ t ∈ I, HasDerivWithinAt E (E' t) I t ∧
      HasDerivWithinAt E' (-(2 * a t) • E t - b t) I t) ∧
    ((0 : ℝ) ∈ I → E 0 = E₀) ∧ (T ∈ I → E T = ET)

/-- Definitional unfolding of `IsMeanBVPSolOn`. -/
theorem isMeanBVPSolOn_def {n : ℕ} (a : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin n))
    (E₀ ET : EuclideanSpace ℝ (Fin n)) (T : ℝ) (I : Set ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsMeanBVPSolOn a b E₀ ET T I E =
      ((∃ E' : ℝ → EuclideanSpace ℝ (Fin n),
        ∀ t ∈ I, HasDerivWithinAt E (E' t) I t ∧
          HasDerivWithinAt E' (-(2 * a t) • E t - b t) I t) ∧
        ((0 : ℝ) ∈ I → E 0 = E₀) ∧ (T ∈ I → E T = ET)) :=
  rfl

/-- Characterization of `IsMeanBVPSolOn`. -/
@[simp, grind =]
theorem isMeanBVPSolOn_iff {n : ℕ} {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)}
    {E₀ ET : EuclideanSpace ℝ (Fin n)} {T : ℝ} {I : Set ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsMeanBVPSolOn a b E₀ ET T I E ↔
      (∃ E' : ℝ → EuclideanSpace ℝ (Fin n),
        ∀ t ∈ I, HasDerivWithinAt E (E' t) I t ∧
          HasDerivWithinAt E' (-(2 * a t) • E t - b t) I t) ∧
        ((0 : ℝ) ∈ I → E 0 = E₀) ∧ (T ∈ I → E T = ET) :=
  Iff.rfl

/-- Subset monotonicity for `IsMeanBVPSolOn`. -/
theorem IsMeanBVPSolOn.mono {n : ℕ} {a : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n)}
    {E₀ ET : EuclideanSpace ℝ (Fin n)} {T : ℝ} {I J : Set ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin n)}
    (hE : IsMeanBVPSolOn a b E₀ ET T J E) (hsub : I ⊆ J) :
    IsMeanBVPSolOn a b E₀ ET T I E :=
  ⟨let ⟨E', hE'⟩ := hE.1
   ⟨E', fun t ht ↦ ⟨(hE' t (hsub ht)).1.mono hsub, (hE' t (hsub ht)).2.mono hsub⟩⟩,
   fun h0 ↦ hE.2.1 (hsub h0), fun hT ↦ hE.2.2 (hsub hT)⟩

/-- Cleared polynomial form of the second-order variance boundary value problem:
`2 V(t) (V''(t) + 4 a(t) V(t)) - (V'(t))² + K² = 0` within `I`, with `V 0 = V₀` if `0 ∈ I` and
`V T = VT` if `T ∈ I`. -/
def IsVarBVPClearedSolOn (a : ℝ → ℝ) (K V₀ VT T : ℝ) (I : Set ℝ) (V : ℝ → ℝ) : Prop :=
  (∃ V' V'' : ℝ → ℝ,
    ∀ t ∈ I, HasDerivWithinAt V (V' t) I t ∧ HasDerivWithinAt V' (V'' t) I t ∧
      2 * V t * (V'' t + 4 * a t * V t) - V' t ^ 2 + K ^ 2 = 0) ∧
    ((0 : ℝ) ∈ I → V 0 = V₀) ∧ (T ∈ I → V T = VT)

/-- Definitional unfolding of `IsVarBVPClearedSolOn`. -/
theorem isVarBVPClearedSolOn_def (a : ℝ → ℝ) (K V₀ VT T : ℝ) (I : Set ℝ) (V : ℝ → ℝ) :
    IsVarBVPClearedSolOn a K V₀ VT T I V =
      ((∃ V' V'' : ℝ → ℝ,
        ∀ t ∈ I, HasDerivWithinAt V (V' t) I t ∧ HasDerivWithinAt V' (V'' t) I t ∧
          2 * V t * (V'' t + 4 * a t * V t) - V' t ^ 2 + K ^ 2 = 0) ∧
        ((0 : ℝ) ∈ I → V 0 = V₀) ∧ (T ∈ I → V T = VT)) :=
  rfl

/-- Characterization of `IsVarBVPClearedSolOn`. -/
@[simp, grind =]
theorem isVarBVPClearedSolOn_iff {a : ℝ → ℝ} {K V₀ VT T : ℝ} {I : Set ℝ} {V : ℝ → ℝ} :
    IsVarBVPClearedSolOn a K V₀ VT T I V ↔
      (∃ V' V'' : ℝ → ℝ,
        ∀ t ∈ I, HasDerivWithinAt V (V' t) I t ∧ HasDerivWithinAt V' (V'' t) I t ∧
          2 * V t * (V'' t + 4 * a t * V t) - V' t ^ 2 + K ^ 2 = 0) ∧
        ((0 : ℝ) ∈ I → V 0 = V₀) ∧ (T ∈ I → V T = VT) :=
  Iff.rfl

/-- Subset monotonicity for `IsVarBVPClearedSolOn`. -/
theorem IsVarBVPClearedSolOn.mono {a : ℝ → ℝ} {K V₀ VT T : ℝ} {I J : Set ℝ} {V : ℝ → ℝ}
    (hV : IsVarBVPClearedSolOn a K V₀ VT T J V) (hsub : I ⊆ J) :
    IsVarBVPClearedSolOn a K V₀ VT T I V :=
  ⟨let ⟨V', V'', h⟩ := hV.1
   ⟨V', V'', fun t ht ↦
     ⟨(h t (hsub ht)).1.mono hsub, (h t (hsub ht)).2.1.mono hsub, (h t (hsub ht)).2.2⟩⟩,
   fun h0 ↦ hV.2.1 (hsub h0), fun hT ↦ hV.2.2 (hsub hT)⟩

/-- Nonvanishing divided form of the second-order variance boundary value problem: `V t ≠ 0` and
`V''(t) + 4 a(t) V(t) - ((V'(t))² - K²) / (2 V(t)) = 0` within `I`, with `V 0 = V₀` if `0 ∈ I`
and `V T = VT` if `T ∈ I`. -/
def IsVarBVPDivSolOn (a : ℝ → ℝ) (K V₀ VT T : ℝ) (I : Set ℝ) (V : ℝ → ℝ) : Prop :=
  (∃ V' V'' : ℝ → ℝ,
    ∀ t ∈ I, HasDerivWithinAt V (V' t) I t ∧ HasDerivWithinAt V' (V'' t) I t ∧
      V t ≠ 0 ∧ V'' t + 4 * a t * V t - (V' t ^ 2 - K ^ 2) / (2 * V t) = 0) ∧
    ((0 : ℝ) ∈ I → V 0 = V₀) ∧ (T ∈ I → V T = VT)

/-- Definitional unfolding of `IsVarBVPDivSolOn`. -/
theorem isVarBVPDivSolOn_def (a : ℝ → ℝ) (K V₀ VT T : ℝ) (I : Set ℝ) (V : ℝ → ℝ) :
    IsVarBVPDivSolOn a K V₀ VT T I V =
      ((∃ V' V'' : ℝ → ℝ,
        ∀ t ∈ I, HasDerivWithinAt V (V' t) I t ∧ HasDerivWithinAt V' (V'' t) I t ∧
          V t ≠ 0 ∧ V'' t + 4 * a t * V t - (V' t ^ 2 - K ^ 2) / (2 * V t) = 0) ∧
        ((0 : ℝ) ∈ I → V 0 = V₀) ∧ (T ∈ I → V T = VT)) :=
  rfl

/-- Characterization of `IsVarBVPDivSolOn`. -/
@[simp, grind =]
theorem isVarBVPDivSolOn_iff {a : ℝ → ℝ} {K V₀ VT T : ℝ} {I : Set ℝ} {V : ℝ → ℝ} :
    IsVarBVPDivSolOn a K V₀ VT T I V ↔
      (∃ V' V'' : ℝ → ℝ,
        ∀ t ∈ I, HasDerivWithinAt V (V' t) I t ∧ HasDerivWithinAt V' (V'' t) I t ∧
          V t ≠ 0 ∧ V'' t + 4 * a t * V t - (V' t ^ 2 - K ^ 2) / (2 * V t) = 0) ∧
        ((0 : ℝ) ∈ I → V 0 = V₀) ∧ (T ∈ I → V T = VT) :=
  Iff.rfl

/-- Subset monotonicity for `IsVarBVPDivSolOn`. -/
theorem IsVarBVPDivSolOn.mono {a : ℝ → ℝ} {K V₀ VT T : ℝ} {I J : Set ℝ} {V : ℝ → ℝ}
    (hV : IsVarBVPDivSolOn a K V₀ VT T J V) (hsub : I ⊆ J) :
    IsVarBVPDivSolOn a K V₀ VT T I V :=
  ⟨let ⟨V', V'', h⟩ := hV.1
   ⟨V', V'', fun t ht ↦
     ⟨(h t (hsub ht)).1.mono hsub, (h t (hsub ht)).2.1.mono hsub, (h t (hsub ht)).2.2⟩⟩,
   fun h0 ↦ hV.2.1 (hsub h0), fun hT ↦ hV.2.2 (hsub hT)⟩

/-- Any nonvanishing divided variance BVP solution `IsVarBVPDivSolOn` also satisfies the cleared
polynomial form `IsVarBVPClearedSolOn`. -/
theorem IsVarBVPDivSolOn.to_cleared {a : ℝ → ℝ} {K V₀ VT T : ℝ} {I : Set ℝ} {V : ℝ → ℝ}
    (hV : IsVarBVPDivSolOn a K V₀ VT T I V) :
    IsVarBVPClearedSolOn a K V₀ VT T I V := by
  obtain ⟨⟨V', V'', h⟩, h0, hT⟩ := hV
  refine ⟨⟨V', V'', fun t ht ↦ ?_⟩, h0, hT⟩
  obtain ⟨hd1, hd2, hne, heq⟩ := h t ht
  have h2V : 2 * V t ≠ 0 := mul_ne_zero two_ne_zero hne
  refine ⟨hd1, hd2, ?_⟩
  have hmul := congrArg (fun x ↦ (2 * V t) * x) heq
  simp only [mul_zero] at hmul
  rw [mul_sub, mul_div_cancel₀ _ h2V] at hmul
  linarith

/-- Any cleared polynomial variance BVP solution `IsVarBVPClearedSolOn` that is nonvanishing on
`I` satisfies the divided form `IsVarBVPDivSolOn` on `I`. -/
theorem IsVarBVPClearedSolOn.to_div {a : ℝ → ℝ} {K V₀ VT T : ℝ} {I : Set ℝ} {V : ℝ → ℝ}
    (hV : IsVarBVPClearedSolOn a K V₀ VT T I V) (hne : ∀ t ∈ I, V t ≠ 0) :
    IsVarBVPDivSolOn a K V₀ VT T I V := by
  obtain ⟨⟨V', V'', h⟩, h0, hT⟩ := hV
  refine ⟨⟨V', V'', fun t ht ↦ ?_⟩, h0, hT⟩
  obtain ⟨hd1, hd2, heq⟩ := h t ht
  have hVt : V t ≠ 0 := hne t ht
  have h2V : 2 * V t ≠ 0 := mul_ne_zero two_ne_zero hVt
  refine ⟨hd1, hd2, hVt, ?_⟩
  rw [sub_eq_zero, eq_div_iff h2V]
  linarith

/-- If `(A, B, C)` solves `IsQuadAnsatzODERepairedOn` on `[0, T]`, then `solMean A B p lam E₀`
solves the second-order mean boundary value problem `IsMeanBVPSolOn` with initial value `E₀` and
terminal value `solMean A B p lam E₀ T` on `[0, T]`. -/
theorem solMean_satisfies_meanODE {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (E₀ : EuclideanSpace ℝ (Fin n))
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsMeanBVPSolOn a b E₀ (solMean A B p lam E₀ T) T (Set.Icc 0 T) (solMean A B p lam E₀) := by
  obtain ⟨hA_ric, hB_deriv, _, _⟩ := isQuadAnsatzODERepairedOn_iff.mp hAB
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := hA_ric.continuousOn
  have hB_cont : ContinuousOn B (Set.Icc 0 T) := fun t ht ↦ (hB_deriv t ht).continuousWithinAt
  set E : ℝ → EuclideanSpace ℝ (Fin n) := solMean A B p lam E₀
  set E' : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ B t + lam • jumpFirstMoment p + (2 * A t) • E t
  refine ⟨⟨E', fun t ht ↦ ⟨?_, ?_⟩⟩, fun _ ↦ solMean_zero A B p lam E₀, fun _ ↦ rfl⟩
  · exact hasDerivWithinAt_solMean hA_cont hB_cont ht
  · have h1 := hasDerivWithinAt_solMean (E₀ := E₀) (p := p) (lam := lam) hA_cont hB_cont ht
    have hA_d : HasDerivWithinAt A (-a t - 2 * A t ^ 2) (Set.Icc 0 T) t :=
      ((ODE.isRiccatiSolOn_iff.mp hA_ric) t ht).congr_deriv (by simp; ring)
    have h2A_d : HasDerivWithinAt (fun s ↦ 2 * A s) (2 * (-a t - 2 * A t ^ 2))
        (Set.Icc 0 T) t :=
      hA_d.const_mul 2
    have hsmul := h2A_d.fun_smul h1
    have hconst : HasDerivWithinAt (fun _ ↦ lam • jumpFirstMoment p) 0 (Set.Icc 0 T) t :=
      hasDerivWithinAt_const t (Set.Icc 0 T) (lam • jumpFirstMoment p)
    refine (((hB_deriv t ht).add hconst).add hsmul).congr_deriv ?_
    simp only [add_zero, smul_add, smul_smul]
    module

/-- If `(A, B, C)` solves `IsQuadAnsatzODERepairedOn` on `[0, T]`, then `solVar A p δ lam V₀`
solves `IsVarBVPClearedSolOn` on `[0, T]` with parameter `n * δ ^ 2 + lam * jumpSecondMoment p`,
initial value `V₀`, and terminal value `solVar A p δ lam V₀ T`. -/
theorem solVar_satisfies_varODE_cleared {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ} (V₀ : ℝ)
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsVarBVPClearedSolOn a ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) V₀
      (solVar A p δ lam V₀ T) T (Set.Icc 0 T) (solVar A p δ lam V₀) := by
  obtain ⟨hA_ric, _, _, _⟩ := isQuadAnsatzODERepairedOn_iff.mp hAB
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := hA_ric.continuousOn
  set K : ℝ := (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p
  set V : ℝ → ℝ := solVar A p δ lam V₀
  set V' : ℝ → ℝ := fun t ↦ K + 4 * A t * V t
  set V'' : ℝ → ℝ := fun t ↦ -4 * a t * V t + 8 * A t ^ 2 * V t + 4 * A t * K
  refine ⟨⟨V', V'', fun t ht ↦ ⟨?_, ?_, ?_⟩⟩, fun _ ↦ solVar_zero A p δ lam V₀, fun _ ↦ rfl⟩
  · exact hasDerivWithinAt_solVar hA_cont ht
  · have h1 := hasDerivWithinAt_solVar (n := n) (p := p) (δ := δ) (lam := lam) (V₀ := V₀)
      hA_cont ht
    have hA_d : HasDerivWithinAt A (-a t - 2 * A t ^ 2) (Set.Icc 0 T) t :=
      ((ODE.isRiccatiSolOn_iff.mp hA_ric) t ht).congr_deriv (by simp; ring)
    have h4A_d := hA_d.const_mul 4
    have hmul := h4A_d.fun_mul h1
    refine ((hasDerivWithinAt_const t (Set.Icc 0 T) K).add hmul).congr_deriv ?_
    simp only [V'']
    ring
  · simp only [V', V'']
    ring

/-- Pointwise divided variance ODE on `[0, T]`: if `(A, B, C)` solves
`IsQuadAnsatzODERepairedOn` on `[0, T]`, then `solVar A p δ lam V₀` has first and second
derivatives within `[0, T]` at every `t ∈ [0, T]` and satisfies
`V''(t) + 4 a(t) V(t) - ((V'(t))² - Kₙ²) / (2 V(t)) = 0` wherever `V(t) ≠ 0`, with
`Kₙ = n * δ ^ 2 + lam * jumpSecondMoment p`. -/
theorem solVar_satisfies_varODE_div_at {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ} (V₀ : ℝ)
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    ∃ V' V'' : ℝ → ℝ,
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (solVar A p δ lam V₀) (V' t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt V' (V'' t) (Set.Icc 0 T) t ∧
        (solVar A p δ lam V₀ t ≠ 0 →
          V'' t + 4 * a t * solVar A p δ lam V₀ t -
            (V' t ^ 2 - ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) ^ 2) /
              (2 * solVar A p δ lam V₀ t) = 0) := by
  obtain ⟨⟨V', V'', h⟩, _, _⟩ := solVar_satisfies_varODE_cleared V₀ hAB
  refine ⟨V', V'', fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2, heq⟩ := h t ht
  refine ⟨hd1, hd2, fun hne ↦ ?_⟩
  have h2V : 2 * solVar A p δ lam V₀ t ≠ 0 := mul_ne_zero two_ne_zero hne
  rw [sub_eq_zero, eq_div_iff h2V]
  linarith

/-- Divided form `IsVarBVPDivSolOn` on the nonvanishing locus
`{t ∈ Set.Icc 0 T | solVar A p δ lam V₀ t ≠ 0}`. -/
theorem solVar_satisfies_varODE_div {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ} (V₀ : ℝ)
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsVarBVPDivSolOn a ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) V₀
      (solVar A p δ lam V₀ T) T {t ∈ Set.Icc 0 T | solVar A p δ lam V₀ t ≠ 0}
      (solVar A p δ lam V₀) :=
  ((solVar_satisfies_varODE_cleared V₀ hAB).mono
    (Set.sep_subset (Set.Icc 0 T) (fun t ↦ solVar A p δ lam V₀ t ≠ 0))).to_div
    fun _ ht ↦ ht.2

/-- Divided form `IsVarBVPDivSolOn` on all of `[0, T]` when `0 < V₀` and
`0 ≤ n δ² + λ M₂`. -/
theorem solVar_satisfies_varODE_div_of_pos {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ} {V₀ : ℝ}
    (hK : 0 ≤ (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) (hV₀ : 0 < V₀)
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsVarBVPDivSolOn a ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) V₀
      (solVar A p δ lam V₀ T) T (Set.Icc 0 T) (solVar A p δ lam V₀) :=
  (solVar_satisfies_varODE_cleared V₀ hAB).to_div fun _ ht ↦
    (solVar_pos_of_pos hK hV₀ ht).ne'

/-- Divided form `IsVarBVPDivSolOn` on `(0, T]` when `0 ≤ V₀` and `0 < n δ² + λ M₂` (in
particular when `V₀ = 0`). -/
theorem solVar_satisfies_varODE_div_Ioc {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ} {V₀ : ℝ}
    (hK : 0 < (n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) (hV₀ : 0 ≤ V₀)
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsVarBVPDivSolOn a ((n : ℝ) * δ ^ 2 + lam * jumpSecondMoment p) V₀
      (solVar A p δ lam V₀ T) T (Set.Ioc 0 T) (solVar A p δ lam V₀) :=
  ((solVar_satisfies_varODE_cleared V₀ hAB).mono Set.Ioc_subset_Icc_self).to_div fun _ ht ↦
    (solVar_pos_of_nonneg_Ioc (isQuadAnsatzODERepairedOn_iff.mp hAB).1.continuousOn hK hV₀ ht).ne'

/-- At zero initial expectation `E₀ = 0`, `literalMean A B p lam 0` coincides with
`solMean A B p lam 0`. -/
theorem literalMean_zero_eq_solMean {n : ℕ} (A : ℝ → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) :
    literalMean A B p lam 0 t = solMean A B p lam 0 t := by
  simp [literalMean_apply, solMean_apply]

/-- At zero initial expectation `E₀ = 0`, `literalMean A B p lam 0` satisfies `IsMeanBVPSolOn`
with initial value `0` and terminal value `fundMean A B p lam T` on `[0, T]`. -/
theorem literalMean_zero_satisfies_meanODE {n : ℕ} {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin n)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ → ℝ}
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsMeanBVPSolOn a b 0 (fundMean A B p lam T) T (Set.Icc 0 T) (literalMean A B p lam 0) := by
  have hsol := solMean_satisfies_meanODE (0 : EuclideanSpace ℝ (Fin n)) hAB
  have heq : literalMean A B p lam 0 = solMean A B p lam 0 :=
    funext fun t ↦ literalMean_zero_eq_solMean A B p lam t
  have hT_eq : solMean A B p lam 0 T = fundMean A B p lam T := by
    simp [solMean_apply]
  rw [hT_eq, ← heq] at hsol
  exact hsol

/-- In dimension `n = 1` with zero initial variance `V₀ = 0`, `literalVar A p δ lam 0` coincides
with `solVar A p δ lam 0`. -/
theorem literalVar_one_zero_eq_solVar (A : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 1) → ℝ) (δ lam t : ℝ) :
    literalVar A p δ lam 0 t = solVar A p δ lam 0 t := by
  simp [literalVar_apply, solVar_apply, fundVar_apply]

/-- In dimension `n = 1` with zero initial variance `V₀ = 0`, `literalVar A p δ lam 0` satisfies
the cleared variance BVP with `K = δ² + λ M₂` on all of `[0, T]`. -/
theorem literalVar_one_zero_satisfies_varODE_cleared {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin 1)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin 1)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin 1)} {C : ℝ → ℝ}
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsVarBVPClearedSolOn a (δ ^ 2 + lam * jumpSecondMoment p) 0
      (literalVar A p δ lam 0 T) T (Set.Icc 0 T) (literalVar A p δ lam 0) := by
  have hsol := solVar_satisfies_varODE_cleared 0 hAB
  have heq : literalVar A p δ lam 0 = solVar A p δ lam 0 :=
    funext fun t ↦ literalVar_one_zero_eq_solVar A p δ lam t
  have hK : ((1 : ℕ) : ℝ) * δ ^ 2 + lam * jumpSecondMoment p =
      δ ^ 2 + lam * jumpSecondMoment p := by
    simp
  rw [← heq, hK] at hsol
  exact hsol

/-- In dimension `n = 1` with zero initial variance `V₀ = 0` and `0 < δ ^ 2 + lam * M₂`,
`literalVar A p δ lam 0` satisfies `IsVarBVPDivSolOn` on `(0, T]` with
`K = δ ^ 2 + lam * jumpSecondMoment p`, initial value `0`, and terminal value
`literalVar A p δ lam 0 T`. -/
theorem literalVar_one_zero_satisfies_varODE_div_Ioc {a : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin 1)} {c : ℝ → ℝ} {AT : ℝ}
    {BT : EuclideanSpace ℝ (Fin 1)} {CT : ℝ} {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {δ lam T : ℝ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin 1)} {C : ℝ → ℝ}
    (hK : 0 < δ ^ 2 + lam * jumpSecondMoment p)
    (hAB : IsQuadAnsatzODERepairedOn a b c AT BT CT p δ lam T (Set.Icc 0 T) A B C) :
    IsVarBVPDivSolOn a (δ ^ 2 + lam * jumpSecondMoment p) 0
      (literalVar A p δ lam 0 T) T (Set.Ioc 0 T) (literalVar A p δ lam 0) := by
  have hK1 : 0 < ((1 : ℕ) : ℝ) * δ ^ 2 + lam * jumpSecondMoment p := by simpa using hK
  have hsol := solVar_satisfies_varODE_div_Ioc hK1 le_rfl hAB
  have heq : literalVar A p δ lam 0 = solVar A p δ lam 0 :=
    funext fun t ↦ literalVar_one_zero_eq_solVar A p δ lam t
  have hKeq : ((1 : ℕ) : ℝ) * δ ^ 2 + lam * jumpSecondMoment p =
      δ ^ 2 + lam * jumpSecondMoment p := by
    simp
  rw [← heq, hKeq] at hsol
  exact hsol

end Theorem2MomentODEs

/-! ### 4. Source Erratum #3 Counterexamples and Non-Vacuity Witness -/

section ErrataAndWitnesses

private lemma isRiccatiSolOn_inv_two_mul_add_one :
    ODE.IsRiccatiSolOn (fun _ : ℝ ↦ -(0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ -2)
      (fun t ↦ (2 * (t + 1))⁻¹) (Set.Icc 0 1) :=
  ODE.isRiccatiSolOn_iff.mpr fun t ht ↦ by
    have hpos : 0 < t + 1 := by linarith [ht.1]
    have hne : 2 * (t + 1) ≠ 0 := mul_ne_zero two_ne_zero hpos.ne'
    have hAd := (((hasDerivAt_id t).add_const 1).const_mul 2).inv hne |>.hasDerivWithinAt
      (s := Set.Icc 0 1)
    refine hAd.congr_deriv ?_
    simp only [id_eq, mul_one, neg_zero, zero_mul, add_zero]
    field_simp [hne]
    ring

private lemma deriv_data_quad_Icc_zero_one {V V' V'' : ℝ → ℝ}
    (hV_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, V t = t ^ 2 + t + 1)
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V (V' t) (Set.Icc 0 1) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt V' (V'' t) (Set.Icc 0 1) t) :
    V' 0 = 1 ∧ V'' 0 = 2 := by
  have hV'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, V' t = 2 * t + 1 := fun t ht ↦ by
    have hd1 := (h1 t ht).congr (fun s hs ↦ (hV_eq s hs).symm) (hV_eq t ht).symm
    have hd2 : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 + s + 1) (2 * t + 1) (Set.Icc 0 1) t := by
      simpa using ((((hasDerivAt_pow 2 t).add (hasDerivAt_id t)).add_const 1).hasDerivWithinAt
        (s := Set.Icc 0 1)).congr_deriv (by ring)
    exact (hd1.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm.trans
      (hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hd_V' := (h2 0 h0_mem).congr (fun s hs ↦ (hV'_eq s hs).symm) (hV'_eq 0 h0_mem).symm
  have hd_lin : HasDerivWithinAt (fun s : ℝ ↦ 2 * s + 1) 2 (Set.Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).add_const 1).hasDerivWithinAt
      (s := Set.Icc 0 1)
  have hV''0 : V'' 0 = 2 :=
    (hd_V'.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0_mem)).symm.trans
      (hd_lin.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0_mem))
  have hV'0 : V' 0 = 1 := by simpa using hV'_eq 0 h0_mem
  exact ⟨hV'0, hV''0⟩

/-- Counterexample showing that `literalMean` fails `IsMeanBVPSolOn` for nonzero `E₀`: in
dimension `n = 1` with `a ≡ 1`, `b ≡ 0`, `c ≡ 0`, `AT = 0`, `BT = 0`, `CT = 0`, `δ = 1`,
`lam = 0`, `p = TauCeti.heatKernel (1 / 2)`, `T = π / (4 √2)`, and
`E₀ = EuclideanSpace.single 0 1`, the triple `A(t) = (√2)⁻¹ tan (√2 (T - t))`, `B ≡ 0`,
`C(t) = -(1 / 2) * Real.log (Real.cos (√2 (T - t)))` satisfies `IsQuadAnsatzODERepairedOn`
and `IsBoundedRiccatiCond` on `[0, T]`, while `literalMean A B p 0 E₀` is identically `E₀`
and fails `IsMeanBVPSolOn` on `[0, T]`. -/
theorem not_meanODE_literalMean_const_one :
    let a : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let c : ℝ → ℝ := fun _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    let T : ℝ := Real.pi / (4 * Real.sqrt 2)
    let A : ℝ → ℝ := fun t ↦ (Real.sqrt 2)⁻¹ * Real.tan (Real.sqrt 2 * (T - t))
    let B : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let C : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log (Real.cos (Real.sqrt 2 * (T - t)))
    let E₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    0 < T ∧ IsJumpDensity p ∧
      IsQuadAnsatzODERepairedOn a b c 0 0 0 p 1 0 T (Set.Icc 0 T) A B C ∧
      IsBoundedRiccatiCond A B T ∧
      (∀ t : ℝ, literalMean A B p 0 E₀ t = E₀) ∧
      ¬ IsMeanBVPSolOn a b E₀ (literalMean A B p 0 E₀ T) T (Set.Icc 0 T)
          (literalMean A B p 0 E₀) := by
  intro a b c p T A B C E₀
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hT_pos : 0 < T := div_pos Real.pi_pos (mul_pos (by norm_num) hsqrt2)
  have hθ_mem : ∀ t ∈ Set.Icc 0 T,
      Real.sqrt 2 * (T - t) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ht ↦ by
    have hmul : Real.sqrt 2 * T = Real.pi / 4 := by
      dsimp only [T]
      field_simp [hsqrt2.ne']
    have hlo : 0 ≤ Real.sqrt 2 * (T - t) := mul_nonneg hsqrt2.le (sub_nonneg.mpr ht.2)
    have hhi : Real.sqrt 2 * (T - t) ≤ Real.pi / 4 := by
      calc Real.sqrt 2 * (T - t) ≤ Real.sqrt 2 * T :=
            mul_le_mul_of_nonneg_left (sub_le_self T ht.1) hsqrt2.le
        _ = Real.pi / 4 := hmul
    exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr (half_pos Real.pi_pos)) hlo,
      lt_of_le_of_lt hhi (by linarith [Real.pi_pos])⟩
  have hcos_pos : ∀ t ∈ Set.Icc 0 T, 0 < Real.cos (Real.sqrt 2 * (T - t)) := fun t ht ↦
    Real.cos_pos_of_mem_Ioo (hθ_mem t ht)
  have hθ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sqrt 2 * (T - s)) (-Real.sqrt 2) t := fun t ↦ by
    simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (Real.sqrt 2)
  have hA_ric : ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A (Set.Icc 0 T) :=
    ODE.isRiccatiSolOn_iff.mpr fun t ht ↦ by
      have hcos_ne : Real.cos (Real.sqrt 2 * (T - t)) ≠ 0 := (hcos_pos t ht).ne'
      have htan := (Real.hasDerivAt_tan hcos_ne).comp t (hθ_deriv t)
      have hAd := (htan.const_mul (Real.sqrt 2)⁻¹).hasDerivWithinAt (s := Set.Icc 0 T)
      refine hAd.congr_deriv ?_
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      have htrig : 1 / Real.cos (Real.sqrt 2 * (T - t)) ^ 2 =
          1 + Real.tan (Real.sqrt 2 * (T - t)) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_ne]
        exact (Real.cos_sq_add_sin_sq _).symm
      simp only [a, A, zero_mul, add_zero]
      rw [htrig]
      field_simp [hsqrt2.ne']
      rw [hsq]
      ring
  have hB_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt B ((-2 * A t) • B t - (2 * 0 * A t) • jumpFirstMoment p - b t)
        (Set.Icc 0 T) t := fun t _ ↦ by
    simpa [B, b] using hasDerivWithinAt_const t (Set.Icc 0 T) (0 : EuclideanSpace ℝ (Fin 1))
  have hC_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt C
        (-1 / 2 * ‖B t‖ ^ 2 - (1 : ℕ) * 1 ^ 2 * A t -
          0 * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t)
        (Set.Icc 0 T) t := fun t ht ↦ by
    have hcos_ne : Real.cos (Real.sqrt 2 * (T - t)) ≠ 0 := (hcos_pos t ht).ne'
    have hcos_d := (Real.hasDerivAt_cos _).comp t (hθ_deriv t)
    have hlog_d := (Real.hasDerivAt_log hcos_ne).comp t hcos_d
    have hCd := (hlog_d.const_mul (-(1 / 2 : ℝ))).hasDerivWithinAt (s := Set.Icc 0 T)
    refine hCd.congr_deriv ?_
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    simp only [B, c, A, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Nat.cast_one, one_pow, mul_one, zero_mul, sub_zero, zero_sub]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne, hsqrt2.ne']
    rw [hsq]
  have hAB : IsQuadAnsatzODERepairedOn a b c 0 0 0 p 1 0 T (Set.Icc 0 T) A B C := by
    rw [isQuadAnsatzODERepairedOn_iff]
    refine ⟨hA_ric, hB_deriv, hC_deriv, fun _ ↦ ⟨?_, rfl, ?_⟩⟩ <;> simp [A, C]
  have hlit : ∀ t : ℝ, literalMean A B p 0 E₀ t = E₀ := fun t ↦ by
    rw [literalMean_apply, fundMean_apply]
    have hzero : ∫ η in (0 : ℝ)..t,
        Real.exp (2 * riccatiExponent A t η) • (B η + (0 : ℝ) • jumpFirstMoment p) = 0 := by
      simp [B]
    rw [hzero, zero_add]
  refine ⟨hT_pos, isJumpDensity_heatKernel_half 1, hAB,
    isBoundedRiccatiCond_of_isQuadAnsatzODERepairedOn hT_pos.le hAB, hlit, ?_⟩
  intro hmean
  obtain ⟨⟨E', hE'⟩, _, _⟩ := hmean
  have hE'_zero : ∀ t ∈ Set.Icc 0 T, E' t = 0 := fun t ht ↦ by
    have hd1 := ((hE' t ht).1.congr (fun s _ ↦ (hlit s).symm) (hlit t).symm)
    have hd0 := hasDerivWithinAt_const t (Set.Icc 0 T) E₀
    exact (hd1.derivWithin (uniqueDiffOn_Icc hT_pos t ht)).symm.trans
      (hd0.derivWithin (uniqueDiffOn_Icc hT_pos t ht))
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hd2 := ((hE' 0 h0_mem).2.congr (fun s hs ↦ (hE'_zero s hs).symm) (hE'_zero 0 h0_mem).symm)
  have hd_const := hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 T) (0 : EuclideanSpace ℝ (Fin 1))
  have heq : -(2 * a 0) • literalMean A B p 0 E₀ 0 - b 0 = 0 :=
    (hd2.derivWithin (uniqueDiffOn_Icc hT_pos 0 h0_mem)).symm.trans
      (hd_const.derivWithin (uniqueDiffOn_Icc hT_pos 0 h0_mem))
  rw [hlit 0] at heq
  simp only [a, b, mul_one, sub_zero, neg_smul, neg_eq_zero] at heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp [E₀] at hcoord

/-- Counterexample showing that `literalVar` fails both `IsVarBVPClearedSolOn` and
`IsVarBVPDivSolOn` for nonzero `V₀`: in dimension `n = 1` with `a ≡ 0`, `b ≡ 0`, `c ≡ 0`,
`AT = 1 / 4`, `BT = 0`, `CT = 0`, `δ = 1`, `lam = 0`, `p = TauCeti.heatKernel (1 / 2)`,
`T = 1`, and `V₀ = 1`, the triple `A(t) = (2 * (t + 1))⁻¹`, `B ≡ 0`,
`C(t) = -(1 / 2) * Real.log ((t + 1) / 2)` satisfies `IsQuadAnsatzODERepairedOn` and
`IsBoundedRiccatiCond` on `[0, 1]`, while `literalVar A p 1 0 1 t = t ^ 2 + t + 1 > 0` on
`[0, 1]` and fails both `IsVarBVPClearedSolOn` and `IsVarBVPDivSolOn` on `[0, 1]`. -/
theorem not_varODE_literalVar_nonconst_A :
    let a : ℝ → ℝ := fun _ ↦ 0
    let b : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let c : ℝ → ℝ := fun _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    let A : ℝ → ℝ := fun t ↦ (2 * (t + 1))⁻¹
    let B : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let C : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log ((t + 1) / 2)
    IsJumpDensity p ∧
      IsQuadAnsatzODERepairedOn a b c (1 / 4) 0 0 p 1 0 1 (Set.Icc 0 1) A B C ∧
      IsBoundedRiccatiCond A B 1 ∧
      (∀ t ∈ Set.Icc 0 1, literalVar A p 1 0 1 t = t ^ 2 + t + 1 ∧ 0 < literalVar A p 1 0 1 t) ∧
      ¬ IsVarBVPClearedSolOn a (1 ^ 2 + 0 * jumpSecondMoment p) 1
          (literalVar A p 1 0 1 1) 1 (Set.Icc 0 1) (literalVar A p 1 0 1) ∧
      ¬ IsVarBVPDivSolOn a (1 ^ 2 + 0 * jumpSecondMoment p) 1
          (literalVar A p 1 0 1 1) 1 (Set.Icc 0 1) (literalVar A p 1 0 1) := by
  intro a b c p A B C
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < t + 1 := fun t ht ↦ by linarith [ht.1]
  have hA_ric : ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A (Set.Icc 0 1) :=
    isRiccatiSolOn_inv_two_mul_add_one
  have hB_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt B ((-2 * A t) • B t - (2 * 0 * A t) • jumpFirstMoment p - b t)
        (Set.Icc 0 1) t := fun t _ ↦ by
    simpa [B, b] using hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : EuclideanSpace ℝ (Fin 1))
  have hC_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt C
        (-1 / 2 * ‖B t‖ ^ 2 - (1 : ℕ) * 1 ^ 2 * A t -
          0 * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t)
        (Set.Icc 0 1) t := fun t ht ↦ by
    have hne : (t + 1) / 2 ≠ 0 := div_ne_zero (hpos t ht).ne' two_ne_zero
    have hlin : HasDerivAt (fun s : ℝ ↦ (s + 1) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).add_const 1).div_const 2
    have hCd := (((Real.hasDerivAt_log hne).comp t hlin).const_mul
      (-(1 / 2 : ℝ))).hasDerivWithinAt (s := Set.Icc 0 1)
    refine hCd.congr_deriv ?_
    simp only [B, c, A, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Nat.cast_one, one_pow, mul_one, zero_mul, sub_zero, zero_sub]
    field_simp [hne, (hpos t ht).ne']
  have hAB : IsQuadAnsatzODERepairedOn a b c (1 / 4) 0 0 p 1 0 1 (Set.Icc 0 1) A B C := by
    rw [isQuadAnsatzODERepairedOn_iff]
    refine ⟨hA_ric, hB_deriv, hC_deriv, fun _ ↦ ⟨?_, rfl, ?_⟩⟩
    · dsimp only [A]
      norm_num
    · dsimp only [C]
      norm_num
  have hR_eval : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
      riccatiExponent A t η = (1 / 2 : ℝ) * Real.log ((t + 1) / (η + 1)) := fun t ht η hη ↦ by
    have huIcc : Set.uIcc η t ⊆ Set.Icc 0 1 := Set.ordConnected_Icc.uIcc_subset hη ht
    have hF_deriv : ∀ τ ∈ Set.uIcc η t,
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.log (s + 1)) (A τ) τ := fun τ hτ ↦ by
      have hτ_pos := hpos τ (huIcc hτ)
      have hlin := (hasDerivAt_id τ).add_const 1
      refine (((Real.hasDerivAt_log hτ_pos.ne').comp τ hlin).const_mul (1 / 2)).congr_deriv ?_
      simp only [A, one_div, mul_one]
      field_simp [hτ_pos.ne']
    have hA_int : IntervalIntegrable A volume η t :=
      (hA_ric.continuousOn.mono huIcc).intervalIntegrable
    rw [riccatiExponent_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hA_int,
      ← mul_sub, ← Real.log_div (hpos t ht).ne' (hpos η hη).ne']
  have hlit_eval : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      literalVar A p 1 0 1 t = t ^ 2 + t + 1 ∧ 0 < literalVar A p 1 0 1 t := fun t ht ↦ by
    have hI_congr : ∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η) =
        (t + 1) ^ 2 * ∫ η in (0 : ℝ)..t, ((η + 1) ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hη
      have hη_mem : η ∈ Set.Icc 0 1 := ⟨hη.1, hη.2.trans ht.2⟩
      rw [hR_eval t ht η hη_mem,
        show 4 * ((1 / 2 : ℝ) * Real.log ((t + 1) / (η + 1))) =
          2 * Real.log ((t + 1) / (η + 1)) by ring,
        show (2 : ℝ) * Real.log ((t + 1) / (η + 1)) =
          ((2 : ℕ) : ℝ) * Real.log ((t + 1) / (η + 1)) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos (div_pos (hpos t ht) (hpos η hη_mem)) 2),
        div_pow, div_eq_mul_inv]
    have hG_deriv : ∀ η ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ ↦ -(s + 1)⁻¹) (((η + 1) ^ 2)⁻¹) η := fun η hη ↦ by
      rw [Set.uIcc_of_le ht.1] at hη
      have hne : η + 1 ≠ 0 := (hpos η ⟨hη.1, hη.2.trans ht.2⟩).ne'
      exact (((hasDerivAt_id η).add_const 1).inv hne).neg.congr_deriv
        (by rw [id_eq, neg_div, neg_neg, one_div])
    have hG_int : IntervalIntegrable (fun η : ℝ ↦ ((η + 1) ^ 2)⁻¹) volume 0 t := by
      have hcont : ContinuousOn (fun η : ℝ ↦ ((η + 1) ^ 2)⁻¹) (Set.uIcc 0 t) := by
        intro η hη
        rw [Set.uIcc_of_le ht.1] at hη
        exact (((continuousAt_id.add continuousAt_const).pow 2).inv₀
          (pow_ne_zero 2 (hpos η ⟨hη.1, hη.2.trans ht.2⟩).ne')).continuousWithinAt
      exact hcont.intervalIntegrable
    have hG_eval : ∫ η in (0 : ℝ)..t, ((η + 1) ^ 2)⁻¹ = 1 - (t + 1)⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int]
      ring
    have heval : literalVar A p 1 0 1 t = t ^ 2 + t + 1 := by
      rw [literalVar_apply, hI_congr, hG_eval]
      have hne : t + 1 ≠ 0 := (hpos t ht).ne'
      field_simp [hne]
      ring
    exact ⟨heval, by rw [heval]; nlinarith [ht.1]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨isJumpDensity_heatKernel_half 1, hAB,
    isBoundedRiccatiCond_of_isQuadAnsatzODERepairedOn zero_le_one hAB, hlit_eval, ?_, ?_⟩
  · intro hcleared
    obtain ⟨⟨V', V'', hV⟩, _, _⟩ := hcleared
    obtain ⟨hV'0, hV''0⟩ := deriv_data_quad_Icc_zero_one (fun s hs ↦ (hlit_eval s hs).1)
      (fun s hs ↦ (hV s hs).1) (fun s hs ↦ (hV s hs).2.1)
    have heq0 := (hV 0 h0_mem).2.2
    rw [(hlit_eval 0 h0_mem).1, hV'0, hV''0] at heq0
    norm_num [a] at heq0
  · intro hdiv
    obtain ⟨⟨V', V'', hV⟩, _, _⟩ := hdiv
    obtain ⟨hV'0, hV''0⟩ := deriv_data_quad_Icc_zero_one (fun s hs ↦ (hlit_eval s hs).1)
      (fun s hs ↦ (hV s hs).1) (fun s hs ↦ (hV s hs).2.1)
    have heq0 := (hV 0 h0_mem).2.2.2
    rw [(hlit_eval 0 h0_mem).1, hV'0, hV''0] at heq0
    norm_num [a] at heq0

/-- Concrete non-degenerate `n = 2` joint witness verifying that `solMean` and `solVar`
simultaneously satisfy `IsMeanBVPSolOn`, `IsVarBVPClearedSolOn`, `IsVarBVPDivSolOn`, strict
positivity of `solVar`, and `IsBoundedRiccatiCond` for nonconstant `A`, nonzero `B` and `b`,
diffusion `δ = 1`, jump rate `lam = 1`, `E₀ ≠ 0`, and `V₀ = 1 > 0`. -/
theorem exists_joint_moment_ode_witness_finTwo :
    let a : ℝ → ℝ := fun _ ↦ 0
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let b : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(t + 1)⁻¹ • v₀
    let c : ℝ → ℝ := fun _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    let A : ℝ → ℝ := fun t ↦ (2 * (t + 1))⁻¹
    let B : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
    let C : ℝ → ℝ :=
      fun t ↦ (1 / 2 : ℝ) * (1 - t) - ((2 : ℝ) + jumpSecondMoment p) / 2 * Real.log ((t + 1) / 2)
    let E₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let V₀ : ℝ := 1
    let K₂ : ℝ := (2 : ℕ) * (1 : ℝ) ^ 2 + 1 * jumpSecondMoment p
    IsJumpDensity p ∧ A 0 ≠ A 1 ∧ B 0 ≠ 0 ∧ E₀ ≠ 0 ∧ 0 < K₂ ∧
      IsQuadAnsatzODERepairedOn a b c (1 / 4) v₀ 0 p 1 1 1 (Set.Icc 0 1) A B C ∧
      IsBoundedRiccatiCond A B 1 ∧
      IsMeanBVPSolOn a b E₀ (solMean A B p 1 E₀ 1) 1 (Set.Icc 0 1) (solMean A B p 1 E₀) ∧
      IsVarBVPClearedSolOn a K₂ V₀ (solVar A p 1 1 V₀ 1) 1 (Set.Icc 0 1) (solVar A p 1 1 V₀) ∧
      IsVarBVPDivSolOn a K₂ V₀ (solVar A p 1 1 V₀ 1) 1 (Set.Icc 0 1) (solVar A p 1 1 V₀) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < solVar A p 1 1 V₀ t := by
  intro a v₀ b c p A B C E₀ V₀ K₂
  have hp : IsJumpDensity p := isJumpDensity_heatKernel_half 2
  have hM₁ : jumpFirstMoment p = 0 := jumpFirstMoment_heatKernel_half 2
  have hM₂ : 0 < jumpSecondMoment p := jumpSecondMoment_heatKernel_half_pos zero_lt_two
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < t + 1 := fun t ht ↦ by linarith [ht.1]
  have hA_ric : ODE.IsRiccatiSolOn (fun t ↦ -a t) (fun _ ↦ 0) (fun _ ↦ -2) A (Set.Icc 0 1) :=
    isRiccatiSolOn_inv_two_mul_add_one
  have hB_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt B ((-2 * A t) • B t - (2 * 1 * A t) • jumpFirstMoment p - b t)
        (Set.Icc 0 1) t := fun t ht ↦ by
    refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) v₀).congr_deriv ?_
    rw [hM₁, smul_zero, sub_zero]
    have hne : t + 1 ≠ 0 := (hpos t ht).ne'
    simp only [B, b, A, neg_smul, sub_neg_eq_add]
    rw [← add_smul]
    convert (zero_smul ℝ v₀).symm using 2
    field_simp [hne]
    ring
  have hC_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt C
        (-1 / 2 * ‖B t‖ ^ 2 - (2 : ℕ) * 1 ^ 2 * A t -
          1 * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t)
        (Set.Icc 0 1) t := fun t ht ↦ by
    have hne : (t + 1) / 2 ≠ 0 := div_ne_zero (hpos t ht).ne' two_ne_zero
    have hlin1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s)) (-(1 / 2 : ℝ)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)).congr_deriv
        (by ring)
    have hlin2 : HasDerivAt (fun s : ℝ ↦ (s + 1) / 2) (1 / 2 : ℝ) t :=
      (((hasDerivAt_id t).add_const 1).div_const 2).congr_deriv (by ring)
    have hlog := ((Real.hasDerivAt_log hne).comp t hlin2).const_mul
      (((2 : ℝ) + jumpSecondMoment p) / 2)
    have hCd := (hlin1.sub hlog).hasDerivWithinAt (s := Set.Icc 0 1)
    refine hCd.congr_deriv ?_
    have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
    rw [hM₁]
    simp only [B, c, A, hv₀_norm, one_pow, mul_one, inner_zero_left, add_zero, Nat.cast_ofNat,
      sub_zero]
    field_simp [hne, (hpos t ht).ne']
    ring
  have hAB : IsQuadAnsatzODERepairedOn a b c (1 / 4) v₀ 0 p 1 1 1 (Set.Icc 0 1) A B C := by
    rw [isQuadAnsatzODERepairedOn_iff]
    refine ⟨hA_ric, hB_deriv, hC_deriv, fun _ ↦ ⟨?_, rfl, ?_⟩⟩
    · dsimp only [A]
      norm_num
    · dsimp only [C]
      norm_num
  have hA_ne : A 0 ≠ A 1 := by
    dsimp only [A]
    norm_num
  have hB_ne : B 0 ≠ 0 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [B, v₀] at hc
  have hE₀_ne : E₀ ≠ 0 := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [E₀] at hc
  exact ⟨hp, hA_ne, hB_ne, hE₀_ne, hK₂, hAB,
    isBoundedRiccatiCond_of_isQuadAnsatzODERepairedOn zero_le_one hAB,
    solMean_satisfies_meanODE E₀ hAB,
    solVar_satisfies_varODE_cleared V₀ hAB,
    solVar_satisfies_varODE_div_of_pos hK₂.le zero_lt_one hAB,
    fun t ht ↦ solVar_pos_of_pos hK₂.le zero_lt_one ht⟩

end ErrataAndWitnesses

end Papers.arxiv_2301_07076

end
