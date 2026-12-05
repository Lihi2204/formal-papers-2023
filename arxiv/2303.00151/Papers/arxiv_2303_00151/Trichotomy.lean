module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00151.Flows
public import TauCeti.Analysis.ODE.Tanh

/-!
# Exponential Trichotomy, Dichotomy Comparison, and Scalar Counterexample

This module formalizes exponential trichotomy and exponential dichotomy for linear non-autonomous
systems `y'(t) = A(t) y(t)` on Banach spaces, proves that exponential dichotomy implies
exponential trichotomy (`Q = 1 - P`), and establishes that the scalar system `x' = -tanh(t) x`
admits an exponential trichotomy (`P = Q = 1`, `β = 2`, `α = 1`) without admitting an exponential
dichotomy.

## Main declarations

* `Papers.arxiv_2303_00151.IsExpTrichotomyWith`, `Papers.arxiv_2303_00151.HasExpTrichotomy`,
  `Papers.arxiv_2303_00151.IsExpDichotomyWith`, `Papers.arxiv_2303_00151.HasExpDichotomy`,
  `Papers.arxiv_2303_00151.isExpTrichotomyWith_sub_iff_isExpDichotomyWith`,
  `Papers.arxiv_2303_00151.HasExpDichotomy.hasExpTrichotomy`: exponential trichotomy and
  dichotomy on Banach spaces.
* `Papers.arxiv_2303_00151.negTanhCoeff`, `Papers.arxiv_2303_00151.negTanhGen`,
  `Papers.arxiv_2303_00151.negTanhFund`, `Papers.arxiv_2303_00151.isExpTrichotomyWith_negTanh`,
  `Papers.arxiv_2303_00151.hasExpTrichotomy_negTanh`,
  `Papers.arxiv_2303_00151.not_hasExpDichotomy_negTanh`: scalar system `x' = -tanh(t) x`
  admitting an exponential trichotomy without exponential dichotomy.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* `\label{def2.2}`, `\label{for2.5}`: `IsExpTrichotomyWith`,
  `HasExpTrichotomy`, `IsExpDichotomyWith`, `HasExpDichotomy`,
  `isExpTrichotomyWith_sub_iff_isExpDichotomyWith`, `HasExpDichotomy.hasExpTrichotomy`.
* `\label{exam2.5}`, `\label{sys2.6}`: `negTanhCoeff`, `negTanhGen`, `negTanhFund`,
  `isLinearSol_negTanhGen`, `isExpTrichotomyWith_negTanh`, `hasExpTrichotomy_negTanh`,
  `not_hasExpDichotomy_negTanh`.

## Formalization Notes

None in the exponential trichotomy definitions, dichotomy comparison, and scalar example
formalized in this module.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2303_00151

/-! ### 1. Exponential Trichotomy and Exponential Dichotomy -/

section TrichotomyDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `IsExpTrichotomyWith A U P Q β α` states that `y' = A(t) y` admits an exponential trichotomy
with fundamental operator `U`, commuting bounded projections `P, Q` satisfying `P + Q - P * Q = 1`,
constant `β ≥ 1`, and exponent `α > 0`. -/
def IsExpTrichotomyWith (A : ℝ → X →L[ℝ] X) (U : ℝ → X ≃L[ℝ] X) (P Q : X →L[ℝ] X)
    (β α : ℝ) : Prop :=
  IsFundamentalOperator A U ∧ IsIdempotentElem P ∧ IsIdempotentElem Q ∧
  1 ≤ β ∧ 0 < α ∧ P * Q = Q * P ∧ P + Q - P * Q = 1 ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ‖(U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (t - s))) ∧
  (∀ s t : ℝ, t ≤ s → 0 ≤ s →
    ‖(U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (s - t))) ∧
  (∀ s t : ℝ, t ≤ s → s ≤ 0 →
    ‖(U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (s - t))) ∧
  (∀ s t : ℝ, s ≤ t → s ≤ 0 →
    ‖(U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (t - s)))

lemma isExpTrichotomyWith_def (A : ℝ → X →L[ℝ] X) (U : ℝ → X ≃L[ℝ] X) (P Q : X →L[ℝ] X)
    (β α : ℝ) :
    IsExpTrichotomyWith A U P Q β α =
      (IsFundamentalOperator A U ∧ IsIdempotentElem P ∧ IsIdempotentElem Q ∧
      1 ≤ β ∧ 0 < α ∧ P * Q = Q * P ∧ P + Q - P * Q = 1 ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        ‖(U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (t - s))) ∧
      (∀ s t : ℝ, t ≤ s → 0 ≤ s →
        ‖(U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (s - t))) ∧
      (∀ s t : ℝ, t ≤ s → s ≤ 0 →
        ‖(U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (s - t))) ∧
      (∀ s t : ℝ, s ≤ t → s ≤ 0 →
        ‖(U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)‖ ≤
          β * Real.exp (-α * (t - s)))) := rfl

@[simp, grind =]
lemma isExpTrichotomyWith_iff {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X}
    {β α : ℝ} :
    IsExpTrichotomyWith A U P Q β α ↔
      IsFundamentalOperator A U ∧ IsIdempotentElem P ∧ IsIdempotentElem Q ∧
      1 ≤ β ∧ 0 < α ∧ P * Q = Q * P ∧ P + Q - P * Q = 1 ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        ‖(U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (t - s))) ∧
      (∀ s t : ℝ, t ≤ s → 0 ≤ s →
        ‖(U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (s - t))) ∧
      (∀ s t : ℝ, t ≤ s → s ≤ 0 →
        ‖(U t : X →L[ℝ] X) * Q * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (s - t))) ∧
      (∀ s t : ℝ, s ≤ t → s ≤ 0 →
        ‖(U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)‖ ≤
          β * Real.exp (-α * (t - s))) := Iff.rfl

/-- `HasExpTrichotomy A` states that `y' = A(t) y` admits an exponential trichotomy on `ℝ`. -/
def HasExpTrichotomy (A : ℝ → X →L[ℝ] X) : Prop :=
  ∃ U P Q β α, IsExpTrichotomyWith A U P Q β α

lemma hasExpTrichotomy_def (A : ℝ → X →L[ℝ] X) :
    HasExpTrichotomy A = ∃ U P Q β α, IsExpTrichotomyWith A U P Q β α := rfl

@[simp, grind =]
lemma hasExpTrichotomy_iff {A : ℝ → X →L[ℝ] X} :
    HasExpTrichotomy A ↔ ∃ U P Q β α, IsExpTrichotomyWith A U P Q β α := Iff.rfl

/-- `IsExpDichotomyWith A U P β α` states that `y' = A(t) y` admits an exponential dichotomy on `ℝ`
with fundamental operator `U`, bounded projection `P`, constant `β ≥ 1`, and exponent `α > 0`. -/
def IsExpDichotomyWith (A : ℝ → X →L[ℝ] X) (U : ℝ → X ≃L[ℝ] X) (P : X →L[ℝ] X)
    (β α : ℝ) : Prop :=
  IsFundamentalOperator A U ∧ IsIdempotentElem P ∧ 1 ≤ β ∧ 0 < α ∧
  (∀ s t : ℝ, s ≤ t →
    ‖(U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (t - s))) ∧
  (∀ s t : ℝ, t ≤ s →
    ‖(U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (s - t)))

lemma isExpDichotomyWith_def (A : ℝ → X →L[ℝ] X) (U : ℝ → X ≃L[ℝ] X) (P : X →L[ℝ] X)
    (β α : ℝ) :
    IsExpDichotomyWith A U P β α =
      (IsFundamentalOperator A U ∧ IsIdempotentElem P ∧ 1 ≤ β ∧ 0 < α ∧
      (∀ s t : ℝ, s ≤ t →
        ‖(U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (t - s))) ∧
      (∀ s t : ℝ, t ≤ s →
        ‖(U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)‖ ≤
          β * Real.exp (-α * (s - t)))) := rfl

@[simp, grind =]
lemma isExpDichotomyWith_iff {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X} {P : X →L[ℝ] X}
    {β α : ℝ} :
    IsExpDichotomyWith A U P β α ↔
      IsFundamentalOperator A U ∧ IsIdempotentElem P ∧ 1 ≤ β ∧ 0 < α ∧
      (∀ s t : ℝ, s ≤ t →
        ‖(U t : X →L[ℝ] X) * P * ((U s).symm : X →L[ℝ] X)‖ ≤ β * Real.exp (-α * (t - s))) ∧
      (∀ s t : ℝ, t ≤ s →
        ‖(U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)‖ ≤
          β * Real.exp (-α * (s - t))) := Iff.rfl

/-- `HasExpDichotomy A` states that `y' = A(t) y` admits an exponential dichotomy on `ℝ`. -/
def HasExpDichotomy (A : ℝ → X →L[ℝ] X) : Prop :=
  ∃ U P β α, IsExpDichotomyWith A U P β α

lemma hasExpDichotomy_def (A : ℝ → X →L[ℝ] X) :
    HasExpDichotomy A = ∃ U P β α, IsExpDichotomyWith A U P β α := rfl

@[simp, grind =]
lemma hasExpDichotomy_iff {A : ℝ → X →L[ℝ] X} :
    HasExpDichotomy A ↔ ∃ U P β α, IsExpDichotomyWith A U P β α := Iff.rfl

/-- Algebraic trichotomy identity `(1 - P) * (1 - Q) = 0` from `P + Q - P * Q = 1`. -/
theorem IsExpTrichotomyWith.one_sub_mul_one_sub {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α) :
    (1 - P) * (1 - Q) = 0 := by
  calc (1 - P) * (1 - Q) = 1 - (P + Q - P * Q) := by noncomm_ring
    _ = 0 := by rw [hT.2.2.2.2.2.2.1, sub_self]

/-- Algebraic trichotomy identity `1 - Q = P - P * Q` from `P + Q - P * Q = 1`. -/
theorem IsExpTrichotomyWith.one_sub_Q_eq {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α) :
    1 - Q = P - P * Q := by rw [← hT.2.2.2.2.2.2.1]; abel

/-- Algebraic trichotomy identity `1 - P = Q - P * Q` from `P + Q - P * Q = 1`. -/
theorem IsExpTrichotomyWith.one_sub_P_eq {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α) :
    1 - P = Q - P * Q := by rw [← hT.2.2.2.2.2.2.1]; abel

/-- Taking `Q = 1 - P` in exponential trichotomy recovers exponential dichotomy with projection
`P`. -/
theorem isExpTrichotomyWith_sub_iff_isExpDichotomyWith {A : ℝ → X →L[ℝ] X}
    {U : ℝ → X ≃L[ℝ] X} {P : X →L[ℝ] X} {β α : ℝ} :
    IsExpTrichotomyWith A U P (1 - P) β α ↔ IsExpDichotomyWith A U P β α := by
  constructor
  · rintro ⟨hU, hP, _, hβ, hα, _, _, hb1, hb2, hb3, hb4⟩
    refine ⟨hU, hP, hβ, hα, fun s t hst ↦ ?_, fun s t hts ↦ ?_⟩
    · rcases le_total 0 s with hs | hs
      · exact hb1 s t hs hst
      · simpa only [sub_sub_cancel] using hb4 s t hst hs
    · rcases le_total 0 s with hs | hs
      · exact hb2 s t hts hs
      · exact hb3 s t hts hs
  · rintro ⟨hU, hP, hβ, hα, hb1, hb2⟩
    have hP2 : P * P = P := hP
    have h1P : IsIdempotentElem (1 - P) := by
      change (1 - P) * (1 - P) = 1 - P
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hP2]; abel
    have hcomm : P * (1 - P) = (1 - P) * P := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hP2]
    have hsum : P + (1 - P) - P * (1 - P) = 1 := by
      rw [mul_sub, mul_one, hP2, sub_self, sub_zero, add_sub_cancel]
    refine ⟨hU, hP, h1P, hβ, hα, hcomm, hsum,
      fun s t _ hst ↦ hb1 s t hst, fun s t hts _ ↦ hb2 s t hts,
      fun s t hts _ ↦ hb2 s t hts, fun s t hst _ ↦ ?_⟩
    simpa only [sub_sub_cancel] using hb1 s t hst

/-- Every linear system admitting an exponential dichotomy on `ℝ` also admits an exponential
trichotomy on `ℝ`. -/
theorem HasExpDichotomy.hasExpTrichotomy {A : ℝ → X →L[ℝ] X} (h : HasExpDichotomy A) :
    HasExpTrichotomy A := by
  rcases h with ⟨U, P, β, α, hD⟩
  exact ⟨U, P, 1 - P, β, α, isExpTrichotomyWith_sub_iff_isExpDichotomyWith.mpr hD⟩

end TrichotomyDefs

/-! ### 2. Scalar System `x' = -tanh(t) x` (Trichotomy Without Dichotomy) -/

section NegTanhExample

/-- Coefficient `-(e^t - e^{-t}) / (e^t + e^{-t}) = -tanh(t)` of `x' = -tanh(t) x`. -/
noncomputable def negTanhCoeff (t : ℝ) : ℝ :=
  -(Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t))

lemma negTanhCoeff_def (t : ℝ) :
    negTanhCoeff t = -(Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) := rfl

/-- Identification `negTanhCoeff t = -Real.tanh t`. -/
@[simp, grind =]
theorem negTanhCoeff_eq_neg_tanh (t : ℝ) : negTanhCoeff t = -Real.tanh t := by
  have hpos : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
  rw [negTanhCoeff_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp [hpos.ne']

/-- Bounded linear generator `t ↦ negTanhCoeff t • id` on `ℝ`. -/
noncomputable def negTanhGen (t : ℝ) : ℝ →L[ℝ] ℝ :=
  negTanhCoeff t • ContinuousLinearMap.id ℝ ℝ

lemma negTanhGen_def (t : ℝ) :
    negTanhGen t = negTanhCoeff t • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
lemma negTanhGen_apply (t x : ℝ) : negTanhGen t x = negTanhCoeff t * x := rfl

/-- Fundamental operator `t ↦ (cosh t)⁻¹ • id` on `ℝ` for `x' = -tanh(t) x`. -/
noncomputable def negTanhFund (t : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((Real.cosh t)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (Real.cosh t • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [mul_inv_cancel₀ (Real.cosh_pos t).ne', ← mul_assoc])
    (fun x ↦ by simp [inv_mul_cancel₀ (Real.cosh_pos t).ne', ← mul_assoc])

lemma negTanhFund_def (t : ℝ) :
    negTanhFund t =
      ContinuousLinearEquiv.equivOfInverse
        ((Real.cosh t)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
        (Real.cosh t • ContinuousLinearMap.id ℝ ℝ)
        (fun x ↦ by simp [mul_inv_cancel₀ (Real.cosh_pos t).ne', ← mul_assoc])
        (fun x ↦ by simp [inv_mul_cancel₀ (Real.cosh_pos t).ne', ← mul_assoc]) := rfl

@[simp, grind =]
lemma negTanhFund_apply (t x : ℝ) : negTanhFund t x = (Real.cosh t)⁻¹ * x := rfl

@[simp, grind =]
lemma negTanhFund_symm_apply (t x : ℝ) : (negTanhFund t).symm x = Real.cosh t * x := rfl

/-- Explicit exponential-quotient formula `(2 / (e^t + e^{-t})) * x` for `negTanhFund t x`. -/
theorem negTanhFund_apply_eq_div (t x : ℝ) :
    negTanhFund t x = 2 / (Real.exp t + Real.exp (-t)) * x := by
  have hpos : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
  rw [negTanhFund_apply, Real.cosh_eq]
  field_simp [hpos.ne']

/-- For every `x₀ ∈ ℝ`, `t ↦ (2 / (e^t + e^{-t})) * x₀` solves `x' = negTanhGen(t) x`. -/
theorem isLinearSol_negTanhGen (x₀ : ℝ) :
    IsLinearSol negTanhGen (fun t ↦ 2 / (Real.exp t + Real.exp (-t)) * x₀) := by
  intro t
  have hfun : (fun τ ↦ 2 / (Real.exp τ + Real.exp (-τ)) * x₀) =
      fun τ ↦ (Real.cosh τ)⁻¹ • x₀ :=
    funext fun τ ↦ by simpa only [negTanhFund_apply, smul_eq_mul] using
      (negTanhFund_apply_eq_div τ x₀).symm
  rw [hfun]
  simpa only [negTanhGen_apply, negTanhCoeff_eq_neg_tanh, smul_eq_mul, ← hfun] using
    TauCeti.hasDerivAt_inv_cosh_smul x₀ t

/-- `negTanhFund` is a fundamental operator for `negTanhGen`. -/
theorem isFundamentalOperator_negTanhFund : IsFundamentalOperator negTanhGen negTanhFund :=
  fun t ↦ (TauCeti.hasDerivAt_inv_cosh_smul (ContinuousLinearMap.id ℝ ℝ) t).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by
      ext; simp [negTanhGen_def, negTanhCoeff_eq_neg_tanh])

/-- The scalar equation `x' = -tanh(t) x` admits an exponential trichotomy with `P = 1`, `Q = 1`,
`β = 2`, and `α = 1`. -/
theorem isExpTrichotomyWith_negTanh : IsExpTrichotomyWith negTanhGen negTanhFund 1 1 2 1 := by
  have hprop_norm : ∀ s t : ℝ,
      ‖(negTanhFund t : ℝ →L[ℝ] ℝ) * 1 * ((negTanhFund s).symm : ℝ →L[ℝ] ℝ)‖ =
        (Real.exp s + Real.exp (-s)) / (Real.exp t + Real.exp (-t)) := by
    intro s t
    have h_op : (negTanhFund t : ℝ →L[ℝ] ℝ) * 1 * ((negTanhFund s).symm : ℝ →L[ℝ] ℝ) =
        ((Real.cosh t)⁻¹ * Real.cosh s) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [mul_comm]
    have hnn : 0 ≤ (Real.cosh t)⁻¹ * Real.cosh s :=
      mul_nonneg (inv_nonneg.mpr (Real.cosh_pos t).le) (Real.cosh_pos s).le
    have hpos_t : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
    rw [h_op, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hnn,
      Real.cosh_eq, Real.cosh_eq]
    field_simp [hpos_t.ne']
  refine ⟨isFundamentalOperator_negTanhFund, IsIdempotentElem.one, IsIdempotentElem.one,
    by norm_num, by norm_num, rfl, by simp, ?_, ?_, ?_, ?_⟩
  · intro s t hs hst
    rw [hprop_norm]
    have hnum : Real.exp s + Real.exp (-s) ≤ 2 * Real.exp s := by
      linarith [Real.exp_le_exp.mpr (by linarith : -s ≤ s)]
    calc (Real.exp s + Real.exp (-s)) / (Real.exp t + Real.exp (-t))
      _ ≤ (2 * Real.exp s) / Real.exp t :=
          div_le_div₀ (by positivity) hnum (Real.exp_pos t)
            (le_add_of_nonneg_right (Real.exp_pos (-t)).le)
      _ = 2 * Real.exp (-1 * (t - s)) := by rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
  · intro s t _ _; simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity
  · intro s t hts hs
    rw [hprop_norm]
    have hnum : Real.exp s + Real.exp (-s) ≤ 2 * Real.exp (-s) := by
      linarith [Real.exp_le_exp.mpr (by linarith : s ≤ -s)]
    calc (Real.exp s + Real.exp (-s)) / (Real.exp t + Real.exp (-t))
      _ ≤ (2 * Real.exp (-s)) / Real.exp (-t) :=
          div_le_div₀ (by positivity) hnum (Real.exp_pos (-t))
            (le_add_of_nonneg_left (Real.exp_pos t).le)
      _ = 2 * Real.exp (-1 * (s - t)) := by rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
  · intro s t _ _; simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity

/-- The scalar equation `x' = -tanh(t) x` possesses an exponential trichotomy on `ℝ`. -/
theorem hasExpTrichotomy_negTanh : HasExpTrichotomy negTanhGen :=
  ⟨negTanhFund, 1, 1, 2, 1, isExpTrichotomyWith_negTanh⟩

/-- The scalar equation `x' = -tanh(t) x` does not admit an exponential dichotomy on `ℝ`. -/
theorem not_hasExpDichotomy_negTanh : ¬ HasExpDichotomy negTanhGen := by
  rintro ⟨U, P, β, α, hU, hP, hβ, hα, hb1, hb2⟩
  have hA_cont : Continuous negTanhGen :=
    ((show Continuous negTanhCoeff from by
      rw [funext negTanhCoeff_eq_neg_tanh]; exact Real.continuous_tanh.neg)).smul continuous_const
  have hU_evol : ∀ t s x : ℝ,
      ((U t : ℝ →L[ℝ] ℝ) * ((U s).symm : ℝ →L[ℝ] ℝ)) x = (Real.cosh t)⁻¹ * Real.cosh s * x := by
    intro t s x
    have h1 := DFunLike.congr_fun (hU.mul_symm_eq_linearODEEvol hA_cont t s) x
    have h2 := DFunLike.congr_fun
      (isFundamentalOperator_negTanhFund.mul_symm_eq_linearODEEvol hA_cont t s) x
    calc ((U t : ℝ →L[ℝ] ℝ) * ((U s).symm : ℝ →L[ℝ] ℝ)) x
      _ = ((negTanhFund t : ℝ →L[ℝ] ℝ) * ((negTanhFund s).symm : ℝ →L[ℝ] ℝ)) x := h1.trans h2.symm
      _ = (Real.cosh t)⁻¹ * Real.cosh s * x := by simp [ContinuousLinearMap.mul_def, mul_assoc]
  let p : ℝ := P 1
  have hp_idem : p * p = p := by
    have h1 : (P * P) 1 = P 1 := DFunLike.congr_fun (show P * P = P from hP) 1
    have h2 : (P * P) 1 = p * p := by
      calc (P * P) 1 = P (p • (1 : ℝ)) := by simp [ContinuousLinearMap.mul_def, p]
        _ = p * p := by rw [P.map_smul, smul_eq_mul]
    exact h2.symm.trans h1
  have hp_cases : p = 0 ∨ p = 1 := by
    rcases mul_eq_zero.mp (show p * (p - 1) = 0 by linear_combination hp_idem) with hp0 | hp1
    · exact Or.inl hp0
    · exact Or.inr (sub_eq_zero.mp hp1)
  have hcosh_gt : ∀ r : ℝ, 2 * β + 1 ≤ r → β < Real.cosh r := fun r hr ↦ by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp r, Real.exp_pos (-r)]
  rcases hp_cases with hp0 | hp1
  · have hP_zero : P = 0 := ContinuousLinearMap.ext fun x ↦ by
      simpa only [smul_eq_mul, mul_one, p, hp0, mul_zero, zero_apply] using P.map_smul x 1
    set s := 2 * β + 1
    have hb := hb2 s 0 (by linarith)
    rw [hP_zero, sub_zero, mul_one] at hb
    have happ := ((U 0 : ℝ →L[ℝ] ℝ) * ((U s).symm : ℝ →L[ℝ] ℝ)).le_opNorm 1
    rw [hU_evol 0 s 1, Real.cosh_zero, inv_one, one_mul, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos s), Real.norm_eq_abs, abs_one, mul_one] at happ
    have hexp_le : Real.exp (-α * (s - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [happ.trans (hb.trans (by nlinarith : β * Real.exp (-α * (s - 0)) ≤ β)),
      hcosh_gt s le_rfl]
  · have hP_one : P = 1 := ContinuousLinearMap.ext fun x ↦ by
      simpa only [smul_eq_mul, mul_one, p, hp1, one_apply_eq_self] using P.map_smul x 1
    set s := -(2 * β + 1)
    have hb := hb1 s 0 (by linarith)
    rw [hP_one, mul_one] at hb
    have happ := ((U 0 : ℝ →L[ℝ] ℝ) * ((U s).symm : ℝ →L[ℝ] ℝ)).le_opNorm 1
    rw [hU_evol 0 s 1, Real.cosh_zero, inv_one, one_mul, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos s), Real.norm_eq_abs, abs_one, mul_one] at happ
    have hexp_le : Real.exp (-α * (0 - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hcs : Real.cosh s = Real.cosh (2 * β + 1) := by
      simpa only [s] using Real.cosh_neg (2 * β + 1)
    linarith [hcs ▸ happ.trans (hb.trans (by nlinarith : β * Real.exp (-α * (0 - s)) ≤ β)),
      hcosh_gt (2 * β + 1) le_rfl]

end NegTanhExample

end Papers.arxiv_2303_00151
