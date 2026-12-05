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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2301_07076.FeedbackLinearization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Module
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Explicit Constant-Coefficient Solutions for Nonpositive Cost (`a ≤ 0`)

Formalization of Section 7 Case ii (`a < 0`, `\label{aEm}`, `\label{aVm}`, and backward Riccati
existence/blowup) and Case iii (`a = 0`, quadratic polynomials) of Olga S. Rozanova and Mikhail V.
Inyakin, *Properties of moments of density for nonlocal mean field game equations with a quadratic
cost function* (`arXiv:2301.07076`, `main.tex`, lines 371–381).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Case ii (`a < 0`, `\label{aEm}`, `\label{aVm}`, Riccati on `Set.Iic T`)**:
  `explicitMeanNeg`, `explicitMeanNeg_def`, `explicitMeanNeg_apply`, `literalMeanNeg`,
  `literalMeanNeg_def`, `literalMeanNeg_apply`, `isMeanODESol_neg_iff`,
  `explicitMeanNeg_solves_ode`, `literalMeanNeg_firstTerm_not_solves_ode`,
  `literalMeanNeg_secondTerm_not_solves_ode`, `explicitVarNeg`, `explicitVarNeg_def`,
  `explicitVarNeg_apply`, `explicitVarNeg_solves_bilinear_ode`,
  `explicitVarNeg_pos_of_nonneg_disc`, `explicitVarNeg_solves_quotient_ode`,
  `isVarBVPDivSolOn_neg_iff`, `riccatiNeg`, `riccatiNeg_def`, `riccatiNeg_apply`,
  `riccatiNeg_self`, `riccatiNeg_solves_terminal_Iic`, `riccatiBNeg`, `riccatiBNeg_def`,
  `riccatiBNeg_apply`, `riccatiBNeg_self`, `isQuadAnsatzODERepairedOn_neg_Iic`,
  `not_exists_riccatiNeg_of_gt`.
- **Case iii (`a = 0`, quadratic polynomials)**:
  `explicitMeanZero`, `explicitMeanZero_def`, `explicitMeanZero_apply`, `isMeanODESol_zero_iff`,
  `explicitMeanZero_solves_ode`, `explicitVarZero`, `explicitVarZero_def`,
  `explicitVarZero_apply`, `explicitVarZero_solves_bilinear_ode_iff`, `explicitVarZero_pos_Ici`,
  `isVarBVPDivSolOn_zero_iff`.

## Source correspondence

- `main.tex`, Section 7 Case ii (`a < 0`, lines 371–377,
  `\label{aEm}`, `\label{aVm}`):
  `explicitMeanNeg_solves_ode`, `isMeanODESol_neg_iff`, `explicitVarNeg_solves_bilinear_ode`,
  `explicitVarNeg_solves_quotient_ode`, `isVarBVPDivSolOn_neg_iff`,
  `riccatiNeg_solves_terminal_Iic`, `isQuadAnsatzODERepairedOn_neg_Iic`,
  `not_exists_riccatiNeg_of_gt`.
- `main.tex`, Section 7 Case iii (`a = 0`, line 381):
  `isMeanODESol_zero_iff`, `explicitVarZero_solves_bilinear_ode_iff`, `isVarBVPDivSolOn_zero_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open MeasureTheory Set
open scoped InnerProductSpace

private lemma hasDerivAt_sqrt_const_mul {c t : ℝ} (hct : 0 < c * t) :
    HasDerivAt (fun s ↦ Real.sqrt (c * s)) (c / (2 * Real.sqrt (c * t))) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact ((Real.hasDerivAt_sqrt hct.ne').comp t hlin).congr_deriv (by ring)

/-! ### 1. Section 7 Case ii (`a < 0`): Hyperbolic solutions and terminal Riccati existence -/

section CaseNeg

/-- Explicit hyperbolic mean formula for `a < 0`:
`Real.sinh (√(-2 * a) * t) • C₁ + Real.cosh (√(-2 * a) * t) • C₂ - (2 * a)⁻¹ • b`. -/
def explicitMeanNeg {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.sinh (Real.sqrt (-2 * a) * t) • C₁ + Real.cosh (Real.sqrt (-2 * a) * t) • C₂ -
    (2 * a)⁻¹ • b

theorem explicitMeanNeg_def {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) :
    explicitMeanNeg a b C₁ C₂ = fun t ↦
      Real.sinh (Real.sqrt (-2 * a) * t) • C₁ + Real.cosh (Real.sqrt (-2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

@[simp, grind =]
theorem explicitMeanNeg_apply {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    explicitMeanNeg a b C₁ C₂ t =
      Real.sinh (Real.sqrt (-2 * a) * t) • C₁ + Real.cosh (Real.sqrt (-2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

/-- Variant hyperbolic mean expression with unscaled/positive-sign square-root arguments:
`Real.sinh (√(2 * t)) • C₁ + Real.cosh (√(2 * a) * t) • C₂ - (2 * a)⁻¹ • b`. -/
def literalMeanNeg {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.sinh (Real.sqrt (2 * t)) • C₁ + Real.cosh (Real.sqrt (2 * a) * t) • C₂ -
    (2 * a)⁻¹ • b

theorem literalMeanNeg_def {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) :
    literalMeanNeg a b C₁ C₂ = fun t ↦
      Real.sinh (Real.sqrt (2 * t)) • C₁ + Real.cosh (Real.sqrt (2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

@[simp, grind =]
theorem literalMeanNeg_apply {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    literalMeanNeg a b C₁ C₂ t =
      Real.sinh (Real.sqrt (2 * t)) • C₁ + Real.cosh (Real.sqrt (2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

/-- When `a < 0`, a trajectory `E : ℝ → EuclideanSpace ℝ (Fin n)` solves the constant-coefficient
mean BVP `IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b) (E 0) (E T) T Set.univ E` on `ℝ` if and only if
there exist `C₁ C₂ : EuclideanSpace ℝ (Fin n)` such that `E t = explicitMeanNeg a b C₁ C₂ t` for
all `t : ℝ`. -/
theorem isMeanODESol_neg_iff {n : ℕ} {a : ℝ} (b : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) (ha : a < 0) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b) (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, E t = explicitMeanNeg a b C₁ C₂ t := by
  have hb_eq : (fun t : ℝ ↦ b + (0 : ℝ) • E t + (0 : ℝ) • deriv E t) = fun _ ↦ b := by
    ext t; simp
  have hα : 2 * a + 0 ≠ 0 := by linarith
  have hΔ : 0 < ODE.dampedDiscriminant 0 (2 * a + 0) := by
    rw [ODE.dampedDiscriminant_apply]; linarith
  have hr1 : ODE.dampedRoot1 0 (2 * a + 0) = Real.sqrt (-2 * a) := by
    rw [ODE.dampedRoot1_apply, neg_zero, zero_pow two_ne_zero, zero_add, zero_sub,
      show -(4 * (2 * a + 0)) = 2 ^ 2 * (-2 * a) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    ring
  have hr2 : ODE.dampedRoot2 0 (2 * a + 0) = -Real.sqrt (-2 * a) := by
    rw [ODE.dampedRoot2_apply, neg_zero, zero_pow two_ne_zero, zero_sub, zero_sub,
      show -(4 * (2 * a + 0)) = 2 ^ 2 * (-2 * a) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    ring
  rw [← hb_eq, corollary2_overdamped_iff T E hα hΔ]
  constructor
  · rintro ⟨D₁, D₂, hE⟩
    refine ⟨D₁ - D₂, D₁ + D₂, fun t ↦ ?_⟩
    have ht := hE t
    rw [hr1, hr2, add_zero] at ht
    rw [ht, explicitMeanNeg_apply]
    set x := Real.sqrt (-2 * a) * t
    have h1 : Real.exp x = Real.cosh x + Real.sinh x := (Real.cosh_add_sinh x).symm
    have h2 : Real.exp (-Real.sqrt (-2 * a) * t) = Real.cosh x - Real.sinh x := by
      rw [show -Real.sqrt (-2 * a) * t = -x by dsimp only [x]; ring]
      exact (Real.cosh_sub_sinh x).symm
    rw [h1, h2]
    simp only [add_smul, sub_smul, smul_add, smul_sub]
    module
  · rintro ⟨C₁, C₂, hE⟩
    refine ⟨(1 / 2 : ℝ) • (C₂ + C₁), (1 / 2 : ℝ) • (C₂ - C₁), fun t ↦ ?_⟩
    have ht := hE t
    rw [hr1, hr2, add_zero, ht, explicitMeanNeg_apply]
    set x := Real.sqrt (-2 * a) * t
    have h1 : Real.exp x = Real.cosh x + Real.sinh x := (Real.cosh_add_sinh x).symm
    have h2 : Real.exp (-Real.sqrt (-2 * a) * t) = Real.cosh x - Real.sinh x := by
      rw [show -Real.sqrt (-2 * a) * t = -x by dsimp only [x]; ring]
      exact (Real.cosh_sub_sinh x).symm
    rw [h1, h2]
    simp only [smul_add, smul_sub, smul_smul]
    module

/-- For `a < 0` and any `b C₁ C₂ : EuclideanSpace ℝ (Fin n)` and `T : ℝ`, the function
`explicitMeanNeg a b C₁ C₂` solves `IsMeanBVPSolOn` for constant coefficients `a` and `b` on
`Set.univ` with boundary values at `0` and `T`. -/
theorem explicitMeanNeg_solves_ode {n : ℕ} {a : ℝ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n))
    (T : ℝ) (ha : a < 0) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b)
      (explicitMeanNeg a b C₁ C₂ 0) (explicitMeanNeg a b C₁ C₂ T) T Set.univ
      (explicitMeanNeg a b C₁ C₂) :=
  (isMeanODESol_neg_iff b T (explicitMeanNeg a b C₁ C₂) ha).mpr ⟨C₁, C₂, fun _ ↦ rfl⟩

/-- For `0 < n`, `T : ℝ`, and `C₁ = EuclideanSpace.single ⟨0, hn⟩ 1`, the function
`literalMeanNeg (-1 / 2) 0 C₁ 0` (whose nonzero term is `Real.sinh (√(2 * t)) • C₁`) does not
satisfy `IsMeanBVPSolOn` for `a = -1 / 2` and `b = 0` on `[0, 1]`. -/
theorem literalMeanNeg_firstTerm_not_solves_ode {n : ℕ} (hn : 0 < n) (T : ℝ) :
    let C₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    ¬ IsMeanBVPSolOn (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 0)
        (literalMeanNeg (-1 / 2) 0 C₁ 0 0) (literalMeanNeg (-1 / 2) 0 C₁ 0 T) T (Set.Icc 0 1)
        (literalMeanNeg (-1 / 2) 0 C₁ 0) := by
  intro C₁ hsol
  have hsub := hsol.mono (Set.Ioo_subset_Icc_self : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc 0 1)
  let v' : ℝ → ℝ := fun s ↦ Real.cosh (Real.sqrt (2 * s)) * (Real.sqrt (2 * s))⁻¹
  let v'' : ℝ → ℝ := fun s ↦
    Real.sinh (Real.sqrt (2 * s)) * ((Real.sqrt (2 * s))⁻¹) ^ 2 -
      Real.cosh (Real.sqrt (2 * s)) * ((Real.sqrt (2 * s)) ^ 3)⁻¹
  have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ literalMeanNeg (-1 / 2) 0 C₁ 0 τ ⟨0, hn⟩)
        (v' s) (Set.Ioo 0 1) s := fun s hs ↦ by
    have hs2 : 0 < 2 * s := by linarith [hs.1]
    have hsinh : HasDerivAt (fun τ ↦ Real.sinh (Real.sqrt (2 * τ))) (v' s) s := by
      have hsq := hasDerivAt_sqrt_const_mul hs2
      refine ((Real.hasDerivAt_sinh (Real.sqrt (2 * s))).comp s hsq).congr_deriv ?_
      dsimp only [v']
      field_simp [(Real.sqrt_pos.mpr hs2).ne']
    have hfun : (fun τ ↦ literalMeanNeg (-1 / 2) 0 C₁ 0 τ ⟨0, hn⟩) =
        fun τ ↦ Real.sinh (Real.sqrt (2 * τ)) := funext fun τ ↦ by
      simp [C₁, EuclideanSpace.single]
    rw [hfun]
    exact hsinh.hasDerivWithinAt
  have h2 : HasDerivWithinAt v' (v'' (1 / 2)) (Set.Ioo 0 1) (1 / 2) := by
    have ht : 0 < (2 : ℝ) * (1 / 2) := by norm_num
    have hsq := hasDerivAt_sqrt_const_mul ht
    have hne : Real.sqrt (2 * (1 / 2)) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hcosh : HasDerivAt (fun τ ↦ Real.cosh (Real.sqrt (2 * τ)))
        (Real.sinh (Real.sqrt (2 * (1 / 2))) * (2 / (2 * Real.sqrt (2 * (1 / 2))))) (1 / 2) :=
      (Real.hasDerivAt_cosh _).comp (1 / 2) hsq
    have hinv : HasDerivAt (fun τ ↦ (Real.sqrt (2 * τ))⁻¹)
        (-(2 / (2 * Real.sqrt (2 * (1 / 2)))) / Real.sqrt (2 * (1 / 2)) ^ 2) (1 / 2) :=
      hsq.inv hne
    refine (hcosh.mul hinv).hasDerivWithinAt.congr_deriv ?_
    dsimp only [v'']
    field_simp [hne]
    ring
  have hne : v'' (1 / 2) + 2 * (-1 / 2 : ℝ) * literalMeanNeg (-1 / 2) 0 C₁ 0 (1 / 2) ⟨0, hn⟩ +
      (0 : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ ≠ 0 := by
    have hcosh1 : 0 < Real.cosh 1 := Real.cosh_pos 1
    have h1eq : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simp only [v'', literalMeanNeg_apply, C₁, h1eq, Real.sqrt_one, one_pow, inv_one, mul_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      EuclideanSpace.single, PiLp.single_apply, ite_true, mul_zero, add_zero, sub_zero]
    linarith
  exact not_isMeanBVPSolOn_of_coord0_secondDeriv_ne hn (-1 / 2) 0 _ _ T (uniqueDiffOn_Ioo 0 1)
    _ (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) h1 h2 hne hsub

/-- For `0 < n`, `T : ℝ`, and `C₂ = EuclideanSpace.single ⟨0, hn⟩ 1`, neither
`literalMeanNeg (-1 / 2) 0 0 C₂` (using `Real.sqrt (2 * (-1 / 2))`) nor
`fun t ↦ Real.cos (Real.sqrt (-(2 * (-1 / 2))) * t) • C₂` satisfies `IsMeanBVPSolOn` for
`a = -1 / 2` and `b = 0` on `[0, 1]`. -/
theorem literalMeanNeg_secondTerm_not_solves_ode {n : ℕ} (hn : 0 < n) (T : ℝ) :
    let C₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let imagCos : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ Real.cos (Real.sqrt (-(2 * (-1 / 2 : ℝ))) * t) • C₂
    ¬ IsMeanBVPSolOn (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 0)
        (literalMeanNeg (-1 / 2) 0 0 C₂ 0) (literalMeanNeg (-1 / 2) 0 0 C₂ T) T (Set.Icc 0 1)
        (literalMeanNeg (-1 / 2) 0 0 C₂) ∧
      ¬ IsMeanBVPSolOn (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ 0)
        (imagCos 0) (imagCos T) T (Set.Icc 0 1) imagCos := by
  intro C₂ imagCos
  constructor
  · intro hsol
    have hconst : (fun τ ↦ literalMeanNeg (-1 / 2) 0 0 C₂ τ ⟨0, hn⟩) = fun _ ↦ (1 : ℝ) :=
      funext fun τ ↦ by
        have hsqrt : Real.sqrt (2 * (-1 / 2 : ℝ)) = 0 := Real.sqrt_eq_zero'.mpr (by norm_num)
        simp [literalMeanNeg_apply, hsqrt, C₂, EuclideanSpace.single]
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ literalMeanNeg (-1 / 2) 0 0 C₂ τ ⟨0, hn⟩)
          0 (Set.Icc 0 1) s := fun s _ ↦ by
      rw [hconst]; exact hasDerivWithinAt_const s (Set.Icc 0 1) (1 : ℝ)
    have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc 0 1) (1 / 2) :=
      hasDerivWithinAt_const (1 / 2) (Set.Icc 0 1) (0 : ℝ)
    have hne : (0 : ℝ) + 2 * (-1 / 2 : ℝ) * literalMeanNeg (-1 / 2) 0 0 C₂ (1 / 2) ⟨0, hn⟩ +
        (0 : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ ≠ 0 := by
      have hval := congrFun hconst (1 / 2)
      dsimp only at hval
      rw [hval]
      simp
    exact not_isMeanBVPSolOn_of_coord0_secondDeriv_ne hn (-1 / 2) 0 _ _ T
      (uniqueDiffOn_Icc zero_lt_one) _ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      (v'' := fun _ ↦ (0 : ℝ)) h1 h2 hne hsol
  · intro hsol
    have hfn : (fun τ ↦ imagCos τ ⟨0, hn⟩) = fun τ ↦ Real.cos τ := funext fun τ ↦ by
      simp [imagCos, C₂, EuclideanSpace.single, show -(2 * (-1 / 2 : ℝ)) = 1 by norm_num]
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ imagCos τ ⟨0, hn⟩) (-Real.sin s) (Set.Icc 0 1) s :=
      fun s _ ↦ by rw [hfn]; exact (Real.hasDerivAt_cos s).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun s ↦ -Real.sin s) (-Real.cos 0) (Set.Icc 0 1) 0 :=
      (Real.hasDerivAt_sin 0).neg.hasDerivWithinAt
    have hne : (-Real.cos 0) + 2 * (-1 / 2 : ℝ) * imagCos 0 ⟨0, hn⟩ +
        (0 : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ ≠ 0 := by
      have h0 := congrFun hfn 0
      dsimp only at h0
      rw [h0, Real.cos_zero]
      simp only [PiLp.zero_apply]
      norm_num
    exact not_isMeanBVPSolOn_of_coord0_secondDeriv_ne hn (-1 / 2) 0 _ _ T
      (uniqueDiffOn_Icc zero_lt_one) _ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
      (v'' := fun s ↦ -Real.cos s) h1 h2 hne hsol

/-- Explicit constant-coefficient variance formula for `a < 0`:
`C₁ + ((8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂)) * Real.exp (2 * √(-2 * a) * t) +`
`C₂ * Real.exp (-2 * √(-2 * a) * t)`. -/
def explicitVarNeg (a K C₁ C₂ t : ℝ) : ℝ :=
  C₁ + ((8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂)) * Real.exp (2 * Real.sqrt (-2 * a) * t) +
    C₂ * Real.exp (-2 * Real.sqrt (-2 * a) * t)

theorem explicitVarNeg_def (a K C₁ C₂ : ℝ) :
    explicitVarNeg a K C₁ C₂ = fun t ↦
      C₁ + ((8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂)) * Real.exp (2 * Real.sqrt (-2 * a) * t) +
        C₂ * Real.exp (-2 * Real.sqrt (-2 * a) * t) :=
  rfl

@[simp, grind =]
theorem explicitVarNeg_apply (a K C₁ C₂ t : ℝ) :
    explicitVarNeg a K C₁ C₂ t =
      C₁ + ((8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂)) * Real.exp (2 * Real.sqrt (-2 * a) * t) +
        C₂ * Real.exp (-2 * Real.sqrt (-2 * a) * t) :=
  rfl

private lemma varNeg_exp_bilinear_sol {a K C₁ D₁ D₂ T : ℝ} (ha : a < 0)
    (hrel : 32 * a * D₁ * D₂ = 8 * a * C₁ ^ 2 + K ^ 2) :
    let V : ℝ → ℝ := fun t ↦
      C₁ + D₁ * Real.exp (2 * Real.sqrt (-2 * a) * t) +
        D₂ * Real.exp (-2 * Real.sqrt (-2 * a) * t)
    IsVarBVPClearedSolOn (fun _ ↦ a) K (V 0) (V T) T Set.univ V := by
  intro V
  let μ := 2 * Real.sqrt (-2 * a)
  have hμsq : μ ^ 2 = -8 * a := by
    dsimp only [μ]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  let V' : ℝ → ℝ := fun t ↦ μ * (D₁ * Real.exp (μ * t) - D₂ * Real.exp (-μ * t))
  let V'' : ℝ → ℝ := fun t ↦ μ ^ 2 * (D₁ * Real.exp (μ * t) + D₂ * Real.exp (-μ * t))
  refine ⟨⟨V', V'', fun t _ ↦ ⟨?_, ?_, ?_⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have he1 : HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_mul μ).exp.congr_deriv (by ring)
    have he2 : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
      simpa [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-μ)).exp
    have hVfn : V = fun s ↦ C₁ + D₁ * Real.exp (μ * s) + D₂ * Real.exp (-μ * s) :=
      funext fun s ↦ by dsimp only [V, μ]; ring_nf
    rw [hVfn]
    refine (((hasDerivAt_const t C₁).add (he1.const_mul D₁)).add
      (he2.const_mul D₂)).hasDerivWithinAt.congr_deriv ?_
    dsimp only [V']
    ring
  · have he1 : HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
      simpa [mul_one] using ((hasDerivAt_id' t).const_mul μ).exp.congr_deriv (by ring)
    have he2 : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
      simpa [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-μ)).exp
    refine (((he1.const_mul D₁).sub (he2.const_mul D₂)).const_mul μ).hasDerivWithinAt.congr_deriv ?_
    dsimp only [V'']
    ring
  · have hVeq : V t = C₁ + D₁ * Real.exp (μ * t) + D₂ * Real.exp (-μ * t) := by
      dsimp only [V, μ]; ring_nf
    have hprod : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by
      rw [← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero]
    rw [hVeq]
    dsimp only [V', V'']
    rw [mul_pow μ, hμsq]
    linear_combination -hrel - 32 * a * D₁ * D₂ * hprod

/-- `explicitVarNeg a K C₁ C₂` satisfies `IsVarBVPClearedSolOn (fun _ ↦ a) K` on `Set.univ`
with boundary values at `0` and `T` whenever `a < 0` and `C₂ ≠ 0`. -/
theorem explicitVarNeg_solves_bilinear_ode {a K C₁ C₂ : ℝ} (T : ℝ)
    (ha : a < 0) (hC₂ : C₂ ≠ 0) :
    IsVarBVPClearedSolOn (fun _ ↦ a) K
      (explicitVarNeg a K C₁ C₂ 0) (explicitVarNeg a K C₁ C₂ T) T Set.univ
      (explicitVarNeg a K C₁ C₂) := by
  have hrel : 32 * a * ((8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂)) * C₂ =
      8 * a * C₁ ^ 2 + K ^ 2 := by
    rw [show 32 * a * ((8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂)) * C₂ =
        (32 * a * C₂) * ((8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂)) by ring,
      mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne) hC₂)]
  simpa [explicitVarNeg_def] using varNeg_exp_bilinear_sol (T := T) ha hrel

/-- When `a < 0`, `0 ≤ C₁`, `0 < C₂`, and `8 * a * C₁² + K² ≤ 0`, `explicitVarNeg a K C₁ C₂ t`
is strictly positive for all `t : ℝ`. -/
theorem explicitVarNeg_pos_of_nonneg_disc {a K C₁ C₂ t : ℝ} (ha : a < 0)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hdisc : 8 * a * C₁ ^ 2 + K ^ 2 ≤ 0) :
    0 < explicitVarNeg a K C₁ C₂ t := by
  rw [explicitVarNeg_apply]
  have hden : 32 * a * C₂ < 0 := by nlinarith
  have hD₁ : 0 ≤ (8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂) :=
    div_nonneg_of_nonpos hdisc hden.le
  have ht1 : 0 ≤ (8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * C₂) * Real.exp (2 * Real.sqrt (-2 * a) * t) :=
    mul_nonneg hD₁ (Real.exp_pos _).le
  have ht2 : 0 < C₂ * Real.exp (-2 * Real.sqrt (-2 * a) * t) :=
    mul_pos hC₂ (Real.exp_pos _)
  linarith

/-- `explicitVarNeg a K C₁ C₂` solves the divided variance BVP `IsVarBVPDivSolOn` on any
nonvanishing set `I` when `a < 0` and `C₂ ≠ 0`. -/
theorem explicitVarNeg_solves_quotient_ode {a K C₁ C₂ T : ℝ} {I : Set ℝ}
    (ha : a < 0) (hC₂ : C₂ ≠ 0) (hne : ∀ t ∈ I, explicitVarNeg a K C₁ C₂ t ≠ 0) :
    IsVarBVPDivSolOn (fun _ ↦ a) K
      (explicitVarNeg a K C₁ C₂ 0) (explicitVarNeg a K C₁ C₂ T) T I
      (explicitVarNeg a K C₁ C₂) :=
  ((explicitVarNeg_solves_bilinear_ode T ha hC₂).mono (Set.subset_univ I)).to_div hne

/-- Characterization of solutions to the divided variance BVP `IsVarBVPDivSolOn` on any nonempty
convex set `I ⊆ ℝ` when `a < 0`: `V` solves `IsVarBVPDivSolOn (fun _ ↦ a) K (V 0) (V T) T I V`
if and only if `V` never vanishes on `I` and agrees on `I` either with `explicitVarNeg a K C₁ C₂`
(`C₂ ≠ 0`) or with `fun t ↦ C₁ + D₁ * Real.exp (2 * √(-2 * a) * t)` where
`8 * a * C₁ ^ 2 + K ^ 2 = 0`. -/
theorem isVarBVPDivSolOn_neg_iff {a K T : ℝ} {I : Set ℝ}
    (ha : a < 0) (hI : Convex ℝ I) (hIne : I.Nonempty) (V : ℝ → ℝ) :
    IsVarBVPDivSolOn (fun _ ↦ a) K (V 0) (V T) T I V ↔
      (∀ t ∈ I, V t ≠ 0) ∧
        ((∃ C₁ C₂ : ℝ, C₂ ≠ 0 ∧ ∀ t ∈ I, V t = explicitVarNeg a K C₁ C₂ t) ∨
         (∃ C₁ D₁ : ℝ, 8 * a * C₁ ^ 2 + K ^ 2 = 0 ∧
           ∀ t ∈ I, V t = C₁ + D₁ * Real.exp (2 * Real.sqrt (-2 * a) * t))) := by
  constructor
  · intro hV
    obtain ⟨t₀, ht₀⟩ := hIne
    obtain ⟨V', V'', c, h⟩ := varDiv_invariant_eq_const hI ht₀ hV
    let μ := 2 * Real.sqrt (-2 * a)
    have hμ : 0 < μ := mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
    have hμsq : μ ^ 2 = -8 * a := by
      dsimp only [μ]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    let C₁ := c / (16 * a)
    have h16a : 16 * a * C₁ = c :=
      mul_div_cancel₀ c (mul_ne_zero (by norm_num) ha.ne)
    let u : ℝ → ℝ := fun t ↦ V t - C₁
    let Afun : ℝ → ℝ := fun t ↦ Real.exp (-μ * t) * (u t + V' t / μ) / 2
    let Bfun : ℝ → ℝ := fun t ↦ Real.exp (μ * t) * (u t - V' t / μ) / 2
    have hA_d : ∀ t ∈ I, HasDerivWithinAt Afun 0 I t := fun t ht ↦ by
      obtain ⟨hd1, hd2, _, _, h2nd⟩ := h t ht
      have he : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
        simpa [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-μ)).exp
      have hcomb : HasDerivWithinAt (fun s ↦ u s + V' s / μ) (V' t + V'' t / μ) I t :=
        (hd1.sub_const C₁).add (hd2.div_const μ)
      refine ((he.hasDerivWithinAt.mul hcomb).div_const 2).congr_deriv ?_
      have heq : V'' t = μ ^ 2 * u t := by
        dsimp only [u]; rw [hμsq]; linarith [h2nd, h16a]
      rw [heq]
      field_simp [hμ.ne']
      ring
    have hB_d : ∀ t ∈ I, HasDerivWithinAt Bfun 0 I t := fun t ht ↦ by
      obtain ⟨hd1, hd2, _, _, h2nd⟩ := h t ht
      have he : HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
        simpa [mul_one] using ((hasDerivAt_id' t).const_mul μ).exp.congr_deriv (by ring)
      have hcomb : HasDerivWithinAt (fun s ↦ u s - V' s / μ) (V' t - V'' t / μ) I t :=
        (hd1.sub_const C₁).sub (hd2.div_const μ)
      refine ((he.hasDerivWithinAt.mul hcomb).div_const 2).congr_deriv ?_
      have heq : V'' t = μ ^ 2 * u t := by
        dsimp only [u]; rw [hμsq]; linarith [h2nd, h16a]
      rw [heq]
      field_simp [hμ.ne']
      ring
    let D₁ := Afun t₀
    let D₂ := Bfun t₀
    have hu_eq : ∀ t ∈ I, u t = D₁ * Real.exp (μ * t) + D₂ * Real.exp (-μ * t) := fun t ht ↦ by
      have hA_bd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hA_d (C := 0)
        (fun _ _ ↦ norm_zero.le) ht₀ ht
      have hB_bd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hB_d (C := 0)
        (fun _ _ ↦ norm_zero.le) ht₀ ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hA_bd hB_bd
      have hp1 : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
        rw [← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero]
      have hp2 : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by
        rw [← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero]
      calc u t = (u t + V' t / μ) / 2 + (u t - V' t / μ) / 2 := by ring
        _ = Afun t * Real.exp (μ * t) + Bfun t * Real.exp (-μ * t) := by
          dsimp only [Afun, Bfun]
          linear_combination -((u t + V' t / μ) / 2) * hp1 - ((u t - V' t / μ) / 2) * hp2
        _ = D₁ * Real.exp (μ * t) + D₂ * Real.exp (-μ * t) := by rw [hA_bd, hB_bd]
    have hrel : 32 * a * D₁ * D₂ = 8 * a * C₁ ^ 2 + K ^ 2 := by
      obtain ⟨_, _, _, hinv, _⟩ := h t₀ ht₀
      have hp : Real.exp (-μ * t₀) * Real.exp (μ * t₀) = 1 := by
        rw [← Real.exp_add, show -μ * t₀ + μ * t₀ = 0 by ring, Real.exp_zero]
      have hprod : 4 * D₁ * D₂ = u t₀ ^ 2 - (V' t₀ / μ) ^ 2 := by
        dsimp only [D₁, D₂, Afun, Bfun]
        linear_combination ((u t₀ ^ 2 - (V' t₀ / μ) ^ 2)) * hp
      have hc_eq : c = 16 * a * C₁ := h16a.symm
      have hV0 : V t₀ = u t₀ + C₁ := by dsimp only [u]; ring
      rw [hc_eq, hV0] at hinv
      have hV'2 : V' t₀ ^ 2 = -8 * a * (u t₀ ^ 2 - 4 * D₁ * D₂) := by
        rw [hprod, div_pow, hμsq]
        calc V' t₀ ^ 2 = (-8 * a) * (V' t₀ ^ 2 / (-8 * a)) :=
              (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ha.ne)).symm
          _ = -8 * a * (u t₀ ^ 2 - (u t₀ ^ 2 - V' t₀ ^ 2 / (-8 * a))) := by ring
      rw [hV'2] at hinv
      linarith
    refine ⟨fun t ht ↦ (h t ht).2.2.1, ?_⟩
    by_cases hD₂ : D₂ = 0
    · refine Or.inr ⟨C₁, D₁, ?_, fun t ht ↦ ?_⟩
      · rw [hD₂, mul_zero] at hrel; linarith
      · have hut := hu_eq t ht
        dsimp only [u] at hut
        rw [hD₂, zero_mul, add_zero] at hut
        dsimp only [μ] at hut
        linarith
    · refine Or.inl ⟨C₁, D₂, hD₂, fun t ht ↦ ?_⟩
      have hD₁ : D₁ = (8 * a * C₁ ^ 2 + K ^ 2) / (32 * a * D₂) :=
        eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne) hD₂) (by linarith [hrel])
      have hut := hu_eq t ht
      dsimp only [u] at hut
      rw [explicitVarNeg_apply, ← hD₁]
      dsimp only [μ] at hut
      rw [show (-2 * Real.sqrt (-2 * a)) * t = -(2 * Real.sqrt (-2 * a)) * t by ring]
      linarith
  · rintro ⟨hne, hform⟩
    have hcl : IsVarBVPClearedSolOn (fun _ ↦ a) K (V 0) (V T) T I V := by
      rcases hform with ⟨C₁, C₂, hC₂, hVeq⟩ | ⟨C₁, D₁, hdisc, hVeq⟩
      · exact isVarBVPClearedSolOn_of_eqOn (explicitVarNeg_solves_bilinear_ode T ha hC₂) hVeq
      · have hrel : 32 * a * D₁ * (0 : ℝ) = 8 * a * C₁ ^ 2 + K ^ 2 := by linarith
        have hVeq' : ∀ t ∈ I, V t = C₁ + D₁ * Real.exp (2 * Real.sqrt (-2 * a) * t) +
            0 * Real.exp (-2 * Real.sqrt (-2 * a) * t) := fun t ht ↦ by rw [hVeq t ht]; ring
        exact isVarBVPClearedSolOn_of_eqOn (varNeg_exp_bilinear_sol (D₂ := 0) (T := T) ha hrel)
          hVeq'
    exact hcl.to_div hne

/-- Explicit Riccati solution `A(t)` for `a < 0` with `r = √(-a / 2)`:
`(AT * Real.cosh (2 * r * (T - t)) - r * Real.sinh (2 * r * (T - t))) /`
`  (Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t)))`. -/
def riccatiNeg (a AT T t : ℝ) : ℝ :=
  let r := Real.sqrt (-a / 2)
  (AT * Real.cosh (2 * r * (T - t)) - r * Real.sinh (2 * r * (T - t))) /
    (Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t)))

theorem riccatiNeg_def (a AT T : ℝ) :
    riccatiNeg a AT T = fun t ↦
      let r := Real.sqrt (-a / 2)
      (AT * Real.cosh (2 * r * (T - t)) - r * Real.sinh (2 * r * (T - t))) /
        (Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t))) :=
  rfl

@[simp, grind =]
theorem riccatiNeg_apply (a AT T t : ℝ) :
    riccatiNeg a AT T t =
      let r := Real.sqrt (-a / 2)
      (AT * Real.cosh (2 * r * (T - t)) - r * Real.sinh (2 * r * (T - t))) /
        (Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t))) :=
  rfl

/-- Terminal value `riccatiNeg a AT T T = AT`. -/
theorem riccatiNeg_self (a AT T : ℝ) : riccatiNeg a AT T T = AT := by
  simp [riccatiNeg_apply]

private lemma riccatiNegDenom_pos {a AT T t : ℝ} (ha : a < 0)
    (hAT : AT ≤ Real.sqrt (-a / 2)) (ht : t ≤ T) :
    let r := Real.sqrt (-a / 2)
    0 < Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t)) := by
  intro r
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hu : 0 ≤ 2 * r * (T - t) := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
  have hsh : 0 ≤ Real.sinh (2 * r * (T - t)) := Real.sinh_nonneg_iff.mpr hu
  have hsh_lt : Real.sinh (2 * r * (T - t)) < Real.cosh (2 * r * (T - t)) := by
    have htanh := Real.tanh_lt_one (2 * r * (T - t))
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)] at htanh
    exact htanh
  have hATr : AT / r ≤ 1 := (div_le_one hr).mpr hAT
  nlinarith [Real.cosh_pos (2 * r * (T - t))]

private lemma hasDerivAt_riccatiNegDenom {a AT T t : ℝ} (ha : a < 0) :
    let r := Real.sqrt (-a / 2)
    let D : ℝ → ℝ := fun s ↦ Real.cosh (2 * r * (T - s)) - (AT / r) * Real.sinh (2 * r * (T - s))
    let D' : ℝ → ℝ :=
      fun s ↦ 2 * AT * Real.cosh (2 * r * (T - s)) - 2 * r * Real.sinh (2 * r * (T - s))
    HasDerivAt D (D' t) t ∧ HasDerivAt D' (-2 * a * D t) t := by
  intro r D D'
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr2 : 2 * r ^ 2 = -a := by
    dsimp only [r]; rw [Real.sq_sqrt (by linarith)]; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * r * (T - s)) (-2 * r) t := by
    simpa using ((hasDerivAt_id' t).const_sub T).const_mul (2 * r)
  have hch : HasDerivAt (fun s ↦ Real.cosh (2 * r * (T - s)))
      (Real.sinh (2 * r * (T - t)) * (-2 * r)) t := (Real.hasDerivAt_cosh _).comp t hlin
  have hsh : HasDerivAt (fun s ↦ Real.sinh (2 * r * (T - s)))
      (Real.cosh (2 * r * (T - t)) * (-2 * r)) t := (Real.hasDerivAt_sinh _).comp t hlin
  constructor
  · refine (hch.sub (hsh.const_mul (AT / r))).congr_deriv ?_
    dsimp only [D']
    field_simp [hr]
    ring
  · refine ((hch.const_mul (2 * AT)).sub (hsh.const_mul (2 * r))).congr_deriv ?_
    dsimp only [D]
    set ch := Real.cosh (2 * r * (T - t))
    set sh := Real.sinh (2 * r * (T - t))
    field_simp [hr]
    linear_combination (r * ch - AT * sh) * hr2

/-- When `a < 0` and `AT ≤ √(-a / 2)`, `riccatiNeg a AT T` solves the Riccati ODE
`A' = -a - 2 * A ^ 2` (`ODE.IsRiccatiSolOn (fun _ ↦ -a) (fun _ ↦ 0) (fun _ ↦ -2)`) on the
backward half-line `Set.Iic T` with terminal value `riccatiNeg a AT T T = AT`. -/
theorem riccatiNeg_solves_terminal_Iic {a AT T : ℝ} (ha : a < 0)
    (hAT : AT ≤ Real.sqrt (-a / 2)) :
    ODE.IsRiccatiSolOn (fun _ ↦ -a) (fun _ ↦ 0) (fun _ ↦ -2) (riccatiNeg a AT T) (Set.Iic T) ∧
      riccatiNeg a AT T T = AT := by
  refine ⟨?_, riccatiNeg_self a AT T⟩
  rw [ODE.isRiccatiSolOn_iff]
  intro t ht
  set r := Real.sqrt (-a / 2)
  let D : ℝ → ℝ := fun s ↦ Real.cosh (2 * r * (T - s)) - (AT / r) * Real.sinh (2 * r * (T - s))
  let D' : ℝ → ℝ := fun s ↦
    2 * AT * Real.cosh (2 * r * (T - s)) - 2 * r * Real.sinh (2 * r * (T - s))
  have hD_pos : 0 < D t := riccatiNegDenom_pos ha hAT ht
  obtain ⟨hdD, hdD'⟩ := hasDerivAt_riccatiNegDenom (AT := AT) (T := T) (t := t) ha
  change HasDerivAt D (D' t) t at hdD
  change HasDerivAt D' (-2 * a * D t) t at hdD'
  have hfn : riccatiNeg a AT T = fun s ↦ D' s / (2 * D s) := funext fun s ↦ by
    rw [riccatiNeg_apply]
    dsimp only [D, D', r]
    rw [← mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    congr 1
    ring
  rw [hfn]
  refine (hdD'.div (hdD.const_mul 2) (by linarith)).hasDerivWithinAt.congr_deriv ?_
  dsimp only
  field_simp [hD_pos.ne']
  ring

/-- Explicit vector-valued function `B(t)` solving the linear companion ODE to `riccatiNeg a AT T`
for `a < 0` and `AT ≤ √(-a / 2)` on `Set.Iic T`, defined with `r = √(-a / 2)` by
`-(lam • jumpFirstMoment p) + D⁻¹ • ((BT + lam • jumpFirstMoment p) + H • b)` where
`D = Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t))` and
`H = Real.sinh (2 * r * (T - t)) / (2 * r) + (AT / (-a)) * (1 - Real.cosh (2 * r * (T - t)))`. -/
def riccatiBNeg {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let r := Real.sqrt (-a / 2)
  let D := Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t))
  let H := Real.sinh (2 * r * (T - t)) / (2 * r) +
      (AT / (-a)) * (1 - Real.cosh (2 * r * (T - t)));
  -(lam • jumpFirstMoment p) + D⁻¹ • ((BT + lam • jumpFirstMoment p) + H • b)

theorem riccatiBNeg_def {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    riccatiBNeg a AT BT T b p lam = fun t ↦
      let r := Real.sqrt (-a / 2)
      let D := Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t))
      let H := Real.sinh (2 * r * (T - t)) / (2 * r) +
          (AT / (-a)) * (1 - Real.cosh (2 * r * (T - t)));
      -(lam • jumpFirstMoment p) + D⁻¹ • ((BT + lam • jumpFirstMoment p) + H • b) :=
  rfl

@[simp, grind =]
theorem riccatiBNeg_apply {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) :
    riccatiBNeg a AT BT T b p lam t =
      let r := Real.sqrt (-a / 2)
      let D := Real.cosh (2 * r * (T - t)) - (AT / r) * Real.sinh (2 * r * (T - t))
      let H := Real.sinh (2 * r * (T - t)) / (2 * r) +
          (AT / (-a)) * (1 - Real.cosh (2 * r * (T - t)));
      -(lam • jumpFirstMoment p) + D⁻¹ • ((BT + lam • jumpFirstMoment p) + H • b) :=
  rfl

/-- Terminal value `riccatiBNeg a AT BT T b p lam T = BT`. -/
theorem riccatiBNeg_self {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    riccatiBNeg a AT BT T b p lam T = BT := by
  simp only [riccatiBNeg_apply, sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, zero_div,
    sub_zero, add_zero, zero_smul, inv_one, one_smul]
  module

private lemma hasDerivWithinAt_riccatiBNeg {n : ℕ} {a AT : ℝ}
    (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (ha : a < 0)
    (hAT : AT ≤ Real.sqrt (-a / 2)) {t : ℝ} (ht : t ∈ Set.Iic T) :
    HasDerivWithinAt (riccatiBNeg a AT BT T b p lam)
      ((-2 * riccatiNeg a AT T t) • riccatiBNeg a AT BT T b p lam t -
        (2 * lam * riccatiNeg a AT T t) • jumpFirstMoment p - b) (Set.Iic T) t := by
  set r := Real.sqrt (-a / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : 2 * r ^ 2 = -a := by dsimp only [r]; rw [Real.sq_sqrt (by linarith)]; ring
  let D : ℝ → ℝ := fun s ↦ Real.cosh (2 * r * (T - s)) - (AT / r) * Real.sinh (2 * r * (T - s))
  let D' : ℝ → ℝ := fun s ↦
    2 * AT * Real.cosh (2 * r * (T - s)) - 2 * r * Real.sinh (2 * r * (T - s))
  let H : ℝ → ℝ := fun s ↦
    Real.sinh (2 * r * (T - s)) / (2 * r) + (AT / (-a)) * (1 - Real.cosh (2 * r * (T - s)))
  have hD_pos : 0 < D t := riccatiNegDenom_pos ha hAT ht
  obtain ⟨hdD, _⟩ := hasDerivAt_riccatiNegDenom (AT := AT) (T := T) (t := t) ha
  change HasDerivAt D (D' t) t at hdD
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * r * (T - s)) (-2 * r) t := by
    simpa using ((hasDerivAt_id' t).const_sub T).const_mul (2 * r)
  have hch : HasDerivAt (fun s ↦ Real.cosh (2 * r * (T - s)))
      (Real.sinh (2 * r * (T - t)) * (-2 * r)) t := (Real.hasDerivAt_cosh _).comp t hlin
  have hsh : HasDerivAt (fun s ↦ Real.sinh (2 * r * (T - s)))
      (Real.cosh (2 * r * (T - t)) * (-2 * r)) t := (Real.hasDerivAt_sinh _).comp t hlin
  have hdH : HasDerivAt H (-D t) t := by
    refine ((hsh.div_const (2 * r)).add (((hasDerivAt_const t (1 : ℝ)).sub hch).const_mul
      (AT / (-a)))).congr_deriv ?_
    dsimp only [D]
    set ch := Real.cosh (2 * r * (T - t))
    set sh := Real.sinh (2 * r * (T - t))
    field_simp [hr.ne', ha.ne]
    linear_combination -(AT * sh) * hr2
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (BT + lam • jumpFirstMoment p) + H s • b
  have hdv : HasDerivAt v ((-D t) • b) t := by
    have h := (hasDerivAt_const t (BT + lam • jumpFirstMoment p)).fun_add (hdH.smul_const b)
    simpa only [v, zero_add] using h
  have hric : riccatiNeg a AT T t = D' t / (2 * D t) := by
    rw [riccatiNeg_apply]
    dsimp only [D, D', r]
    rw [← mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    congr 1
    ring
  have hdinv : HasDerivAt (fun s ↦ (D s)⁻¹) (-2 * riccatiNeg a AT T t * (D t)⁻¹) t := by
    refine (hdD.inv hD_pos.ne').congr_deriv ?_
    rw [hric]
    field_simp [hD_pos.ne']
  have htot := (hasDerivAt_const t (-(lam • jumpFirstMoment p))).fun_add (hdinv.fun_smul hdv)
  have hfn : riccatiBNeg a AT BT T b p lam =
      fun s ↦ -(lam • jumpFirstMoment p) + (D s)⁻¹ • v s :=
    funext fun s ↦ by rw [riccatiBNeg_apply]
  rw [hfn]
  refine htot.hasDerivWithinAt.congr_deriv ?_
  rw [zero_add]
  dsimp only
  simp only [smul_smul, inv_mul_cancel₀ hD_pos.ne', neg_mul, mul_neg, smul_add, smul_neg]
  module

/-- When `a < 0`, `AT ≤ √(-a / 2)`, and `ContinuousOn c (Set.Iic T)`, there exists `C : ℝ → ℝ`
such that `riccatiNeg a AT T`, `riccatiBNeg a AT BT T b p lam`, and `C` satisfy
`IsQuadAnsatzODERepairedOn (fun _ ↦ a) (fun _ ↦ b) c AT BT CT p δ lam T (Set.Iic T)`. -/
theorem isQuadAnsatzODERepairedOn_neg_Iic {n : ℕ} {a AT : ℝ}
    (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ)
    (ha : a < 0) (hAT : AT ≤ Real.sqrt (-a / 2)) (hc : ContinuousOn c (Set.Iic T)) :
    ∃ C : ℝ → ℝ, IsQuadAnsatzODERepairedOn (fun _ ↦ a) (fun _ ↦ b) c AT BT CT p δ lam T
      (Set.Iic T) (riccatiNeg a AT T) (riccatiBNeg a AT BT T b p lam) C := by
  let A := riccatiNeg a AT T
  let B := riccatiBNeg a AT BT T b p lam
  let rhs : ℝ → ℝ := fun t ↦ -1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
    lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t
  have hA := riccatiNeg_solves_terminal_Iic (AT := AT) (T := T) ha hAT
  have hB_der : ∀ t ∈ Set.Iic T, HasDerivWithinAt B
      ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b) (Set.Iic T) t :=
    fun t ht ↦ hasDerivWithinAt_riccatiBNeg BT T b p lam ha hAT ht
  have hrhs_cont : ContinuousOn rhs (Set.Iic T) := by
    have hA_cont : ContinuousOn A (Set.Iic T) := hA.1.continuousOn
    have hB_cont : ContinuousOn B (Set.Iic T) := fun t ht ↦ (hB_der t ht).continuousWithinAt
    exact (((continuousOn_const.mul (hB_cont.norm.pow 2)).sub
      (continuousOn_const.mul hA_cont)).sub (continuousOn_const.mul
      ((continuousOn_const.mul hA_cont).add (continuousOn_const.inner hB_cont)))).sub hc
  refine ⟨fun t ↦ CT + ∫ s in T..t, rhs s, ?_⟩
  rw [isQuadAnsatzODERepairedOn_iff]
  refine ⟨hA.1, hB_der, fun t ht ↦ ?_, fun _ ↦
    ⟨hA.2, riccatiBNeg_self a AT BT T b p lam, by simp⟩⟩
  simpa [rhs, A, B] using
    (hasDerivWithinAt_integral_of_ordConnected Set.ordConnected_Iic hrhs_cont
      (Set.mem_Iic.mpr le_rfl) ht).const_add CT

/-- Sharpness of the terminal Riccati bound for `a < 0`: whenever `√(-a / 2) < AT` and
`t₁ ≤ T - Real.artanh (√(-a / 2) / AT) / (2 * √(-a / 2))`, no function `A : ℝ → ℝ` satisfies
both `ODE.IsRiccatiSolOn (fun _ ↦ -a) (fun _ ↦ 0) (fun _ ↦ -2) A (Set.Icc t₁ T)` and
`A T = AT`. -/
theorem not_exists_riccatiNeg_of_gt {a AT T t₁ : ℝ} (ha : a < 0)
    (hAT : Real.sqrt (-a / 2) < AT)
    (ht₁ : t₁ ≤ T - Real.artanh (Real.sqrt (-a / 2) / AT) / (2 * Real.sqrt (-a / 2)))
    (A : ℝ → ℝ) :
    ¬ (ODE.IsRiccatiSolOn (fun _ ↦ -a) (fun _ ↦ 0) (fun _ ↦ -2) A (Set.Icc t₁ T) ∧
      A T = AT) := by
  rintro ⟨hA, hAT_eq⟩
  set r := Real.sqrt (-a / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hAT_pos : 0 < AT := hr.trans hAT
  have hratio : r / AT ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hr hAT_pos, (div_lt_one hAT_pos).mpr hAT⟩
  let t₀ := T - Real.artanh (r / AT) / (2 * r)
  have ht₀_lt : t₀ < T := by
    have ha_pos : 0 < Real.artanh (r / AT) := Real.artanh_pos hratio
    have hdiv : 0 < Real.artanh (r / AT) / (2 * r) := div_pos ha_pos (by positivity)
    dsimp only [t₀]
    linarith
  have ht₀_mem : t₀ ∈ Set.Icc t₁ T := ⟨ht₁, ht₀_lt.le⟩
  have hT_mem : T ∈ Set.Icc t₁ T := ⟨ht₁.trans ht₀_lt.le, le_rfl⟩
  let φ : ℝ → ℝ := fun t ↦ Real.exp (2 * ∫ s in T..t, A s)
  let φ' : ℝ → ℝ := fun t ↦ 2 * A t * φ t
  let D : ℝ → ℝ := fun s ↦ Real.cosh (2 * r * (T - s)) - (AT / r) * Real.sinh (2 * r * (T - s))
  let D' : ℝ → ℝ := fun s ↦
    2 * AT * Real.cosh (2 * r * (T - s)) - 2 * r * Real.sinh (2 * r * (T - s))
  let W : ℝ → ℝ := fun t ↦ φ' t * D t - φ t * D' t
  have hW_const : ∀ t ∈ Set.Icc t₁ T, HasDerivWithinAt W 0 (Set.Icc t₁ T) t := fun t ht ↦ by
    have hF := hasDerivWithinAt_integral_of_ordConnected Set.ordConnected_Icc
      hA.continuousOn hT_mem ht
    have hφ : HasDerivWithinAt φ (φ' t) (Set.Icc t₁ T) t :=
      ((hF.const_mul 2).exp).congr_deriv (by dsimp only [φ', φ]; ring)
    have hdA : HasDerivWithinAt A (-a - 2 * A t ^ 2) (Set.Icc t₁ T) t :=
      ((ODE.isRiccatiSolOn_iff.mp hA) t ht).congr_deriv (by ring)
    have hφ' : HasDerivWithinAt φ' (-2 * a * φ t) (Set.Icc t₁ T) t := by
      refine (((hdA.const_mul 2).mul hφ)).congr_deriv ?_
      dsimp only [φ']
      ring
    obtain ⟨hdD, hdD'⟩ := hasDerivAt_riccatiNegDenom (AT := AT) (T := T) (t := t) ha
    change HasDerivAt D (D' t) t at hdD
    change HasDerivAt D' (-2 * a * D t) t at hdD'
    refine ((hφ'.mul hdD.hasDerivWithinAt).sub
      (hφ.mul hdD'.hasDerivWithinAt)).congr_deriv ?_
    ring
  have hbd := (convex_Icc t₁ T).norm_image_sub_le_of_norm_hasDerivWithin_le hW_const
    (C := 0) (fun _ _ ↦ norm_zero.le) hT_mem ht₀_mem
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd
  have hWT : W T = 0 := by
    have hφT : φ T = 1 := by simp [φ]
    have hφ'T : φ' T = 2 * AT := by dsimp only [φ']; rw [hφT, hAT_eq]; ring
    have hDT : D T = 1 := by simp [D]
    have hD'T : D' T = 2 * AT := by simp [D']
    dsimp only [W]
    rw [hφT, hφ'T, hDT, hD'T]
    ring
  have hWt₀ : W t₀ = 0 := hbd.trans hWT
  have hu₀ : 2 * r * (T - t₀) = Real.artanh (r / AT) := by
    dsimp only [t₀]; field_simp [hr.ne']; ring
  have htanh : Real.tanh (2 * r * (T - t₀)) = r / AT := by
    rw [hu₀, Real.tanh_artanh ⟨by linarith [hratio.1], hratio.2⟩]
  have hch_pos : 0 < Real.cosh (2 * r * (T - t₀)) := Real.cosh_pos _
  have hsh_eq : Real.sinh (2 * r * (T - t₀)) = (r / AT) * Real.cosh (2 * r * (T - t₀)) := by
    rw [Real.tanh_eq_sinh_div_cosh] at htanh
    exact (div_eq_iff hch_pos.ne').mp htanh
  have hDt₀ : D t₀ = 0 := by
    dsimp only [D]
    rw [hsh_eq]
    field_simp [hr.ne', hAT_pos.ne']
    ring
  have hD't₀ : 0 < D' t₀ := by
    dsimp only [D']
    rw [hsh_eq]
    have hfac : 2 * AT * Real.cosh (2 * r * (T - t₀)) -
        2 * r * (r / AT * Real.cosh (2 * r * (T - t₀))) =
        2 * Real.cosh (2 * r * (T - t₀)) * ((AT ^ 2 - r ^ 2) / AT) := by
      field_simp [hAT_pos.ne']
    rw [hfac]
    have hsq_pos : 0 < AT ^ 2 - r ^ 2 := by nlinarith
    positivity
  have hφ_pos : 0 < φ t₀ := Real.exp_pos _
  dsimp only [W] at hWt₀
  rw [hDt₀, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hWt₀
  rcases hWt₀ with h0 | h0
  · linarith
  · linarith

end CaseNeg

/-! ### 2. Section 7 Case iii (`a = 0`): Quadratic polynomial solutions -/

section CaseZero

/-- Explicit constant-coefficient mean trajectory for `a = 0`:
`C₁ + t • C₂ - (t ^ 2 / 2) • b`. -/
def explicitMeanZero {n : ℕ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  C₁ + t • C₂ - (t ^ 2 / 2) • b

theorem explicitMeanZero_def {n : ℕ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) :
    explicitMeanZero b C₁ C₂ = fun t ↦ C₁ + t • C₂ - (t ^ 2 / 2) • b :=
  rfl

@[simp, grind =]
theorem explicitMeanZero_apply {n : ℕ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    explicitMeanZero b C₁ C₂ t = C₁ + t • C₂ - (t ^ 2 / 2) • b :=
  rfl

/-- When `a = 0`, a trajectory `E : ℝ → EuclideanSpace ℝ (Fin n)` solves
`IsMeanBVPSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ b) (E 0) (E T) T Set.univ E` on `ℝ` if and only if
there exist `C₁ C₂ : EuclideanSpace ℝ (Fin n)` such that `E t = explicitMeanZero b C₁ C₂ t` for
all `t : ℝ`. -/
theorem isMeanODESol_zero_iff {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsMeanBVPSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ b) (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, E t = explicitMeanZero b C₁ C₂ t := by
  have hb_eq : (fun t : ℝ ↦ b + (0 : ℝ) • E t + (0 : ℝ) • deriv E t) = fun _ ↦ b := by
    ext t; simp
  rw [← hb_eq, corollary2_degenerate_undamped_iff T E (by ring) rfl]
  rfl

/-- For any `b C₁ C₂ : EuclideanSpace ℝ (Fin n)` and `T : ℝ`, `explicitMeanZero b C₁ C₂` solves
`IsMeanBVPSolOn` for `a = 0` and constant `b` on `Set.univ` with boundary values at `0` and
`T`. -/
theorem explicitMeanZero_solves_ode {n : ℕ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    IsMeanBVPSolOn (fun _ ↦ (0 : ℝ)) (fun _ ↦ b)
      (explicitMeanZero b C₁ C₂ 0) (explicitMeanZero b C₁ C₂ T) T Set.univ
      (explicitMeanZero b C₁ C₂) :=
  (isMeanODESol_zero_iff b T (explicitMeanZero b C₁ C₂)).mpr ⟨C₁, C₂, fun _ ↦ rfl⟩

/-- Explicit constant-coefficient quadratic variance formula for `a = 0`:
`c₀ + c₁ * t + c₂ * t ^ 2`. -/
def explicitVarZero (c₀ c₁ c₂ t : ℝ) : ℝ :=
  c₀ + c₁ * t + c₂ * t ^ 2

theorem explicitVarZero_def (c₀ c₁ c₂ : ℝ) :
    explicitVarZero c₀ c₁ c₂ = fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 :=
  rfl

@[simp, grind =]
theorem explicitVarZero_apply (c₀ c₁ c₂ t : ℝ) :
    explicitVarZero c₀ c₁ c₂ t = c₀ + c₁ * t + c₂ * t ^ 2 :=
  rfl

/-- `explicitVarZero c₀ c₁ c₂` satisfies `IsVarBVPClearedSolOn (fun _ ↦ (0 : ℝ)) K` on `Set.univ`
with boundary values at `0` and `T` if and only if `4 * c₀ * c₂ - c₁ ^ 2 + K ^ 2 = 0`. -/
theorem explicitVarZero_solves_bilinear_ode_iff (K c₀ c₁ c₂ T : ℝ) :
    IsVarBVPClearedSolOn (fun _ ↦ (0 : ℝ)) K
        (explicitVarZero c₀ c₁ c₂ 0) (explicitVarZero c₀ c₁ c₂ T) T Set.univ
        (explicitVarZero c₀ c₁ c₂) ↔
      4 * c₀ * c₂ - c₁ ^ 2 + K ^ 2 = 0 := by
  let V := explicitVarZero c₀ c₁ c₂
  let W' : ℝ → ℝ := fun t ↦ c₁ + 2 * c₂ * t
  let W'' : ℝ → ℝ := fun _ ↦ 2 * c₂
  have hd1 : ∀ t : ℝ, HasDerivAt V (W' t) t := fun t ↦ by
    have h2' : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by simp)
    have hV : V = fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 := funext (explicitVarZero_apply c₀ c₁ c₂)
    rw [hV]
    refine (((hasDerivAt_const t c₀).add ((hasDerivAt_id' t).const_mul c₁)).add
      (h2'.const_mul c₂)).congr_deriv ?_
    dsimp only [W']
    ring
  have hd2 : ∀ t : ℝ, HasDerivAt W' (W'' t) t := fun t ↦ by
    have hW : W' = fun s ↦ c₁ + (2 * c₂) * s := rfl
    rw [hW]
    refine ((hasDerivAt_const t c₁).add ((hasDerivAt_id' t).const_mul (2 * c₂))).congr_deriv ?_
    dsimp only [W'']
    ring
  constructor
  · intro hsol
    obtain ⟨⟨V', V'', hV⟩, _, _⟩ := isVarBVPClearedSolOn_iff.mp hsol
    have hV' : V' = W' := funext fun t ↦
      ((hasDerivWithinAt_univ.mp (hV t (Set.mem_univ t)).1).deriv).symm.trans (hd1 t).deriv
    have hV'' : V'' 0 = W'' 0 := by
      have hd := hasDerivWithinAt_univ.mp (hV 0 (Set.mem_univ 0)).2.1
      rw [hV'] at hd
      exact hd.deriv.symm.trans (hd2 0).deriv
    have heq := (hV 0 (Set.mem_univ 0)).2.2
    rw [hV', hV''] at heq
    dsimp only [W', W''] at heq
    rw [explicitVarZero_apply] at heq
    linarith
  · intro hrel
    refine ⟨⟨W', W'', fun t _ ↦ ⟨(hd1 t).hasDerivWithinAt, (hd2 t).hasDerivWithinAt, ?_⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    change 2 * explicitVarZero c₀ c₁ c₂ t * (W'' t + 4 * 0 * explicitVarZero c₀ c₁ c₂ t) -
      W' t ^ 2 + K ^ 2 = 0
    rw [explicitVarZero_apply]
    dsimp only [W', W'']
    linarith

/-- Strict positivity `0 < explicitVarZero c₀ c₁ c₂ t` for `0 ≤ t` whenever `0 < c₀`,
`0 ≤ c₁`, and `0 ≤ c₂`. -/
theorem explicitVarZero_pos_Ici {c₀ c₁ c₂ t : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ht : 0 ≤ t) :
    0 < explicitVarZero c₀ c₁ c₂ t := by
  rw [explicitVarZero_apply]
  nlinarith [sq_nonneg t]

/-- Characterization of solutions to the divided variance BVP `IsVarBVPDivSolOn` on any nonempty
convex set `I ⊆ ℝ` when `a = 0`: `V` satisfies
`IsVarBVPDivSolOn (fun _ ↦ (0 : ℝ)) K (V 0) (V T) T I V` if and only if `V` never vanishes on `I`
and coincides on `I` with `explicitVarZero c₀ c₁ c₂` for some `c₀ c₁ c₂ : ℝ` satisfying
`4 * c₀ * c₂ - c₁ ^ 2 + K ^ 2 = 0`. -/
theorem isVarBVPDivSolOn_zero_iff {K T : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hIne : I.Nonempty) (V : ℝ → ℝ) :
    IsVarBVPDivSolOn (fun _ ↦ (0 : ℝ)) K (V 0) (V T) T I V ↔
      (∀ t ∈ I, V t ≠ 0) ∧
        ∃ c₀ c₁ c₂ : ℝ, 4 * c₀ * c₂ - c₁ ^ 2 + K ^ 2 = 0 ∧
          ∀ t ∈ I, V t = explicitVarZero c₀ c₁ c₂ t := by
  constructor
  · intro hV
    obtain ⟨t₀, ht₀⟩ := hIne
    obtain ⟨V', V'', c, h⟩ := varDiv_invariant_eq_const hI ht₀ hV
    let c₂ := c / 4
    let Afun : ℝ → ℝ := fun t ↦ V' t - 2 * c₂ * t
    have hA_d : ∀ t ∈ I, HasDerivWithinAt Afun 0 I t := fun t ht ↦ by
      obtain ⟨_, hd2, _, _, h2nd⟩ := h t ht
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ (2 * c₂) * s) (2 * c₂) I t := by
        simpa using ((hasDerivAt_id' t).const_mul (2 * c₂)).hasDerivWithinAt
      refine (hd2.sub hlin).congr_deriv ?_
      dsimp only [c₂]
      linarith
    let c₁ := Afun t₀
    have hV'_eq : ∀ t ∈ I, V' t = c₁ + 2 * c₂ * t := fun t ht ↦ by
      have hbd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hA_d (C := 0)
        (fun _ _ ↦ norm_zero.le) ht₀ ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd
      dsimp only [Afun] at hbd
      linarith
    let Bfun : ℝ → ℝ := fun t ↦ V t - c₁ * t - c₂ * t ^ 2
    have hB_d : ∀ t ∈ I, HasDerivWithinAt Bfun 0 I t := fun t ht ↦ by
      obtain ⟨hd1, _, _, _, _⟩ := h t ht
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ c₁ * s) c₁ I t := by
        simpa using ((hasDerivAt_id' t).const_mul c₁).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * t) I t := by
        have hsq := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ sq s)
        exact (hsq.congr_deriv (by ring)).hasDerivWithinAt
      refine ((hd1.sub h1).sub (h2.const_mul c₂)).congr_deriv ?_
      linarith [hV'_eq t ht]
    let c₀ := Bfun t₀
    have hV_eq : ∀ t ∈ I, V t = explicitVarZero c₀ c₁ c₂ t := fun t ht ↦ by
      have hbd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hB_d (C := 0)
        (fun _ _ ↦ norm_zero.le) ht₀ ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd
      dsimp only [Bfun] at hbd
      rw [explicitVarZero_apply]
      linarith
    have hrel : 4 * c₀ * c₂ - c₁ ^ 2 + K ^ 2 = 0 := by
      obtain ⟨_, _, _, hinv, _⟩ := h t₀ ht₀
      rw [hV_eq t₀ ht₀, explicitVarZero_apply, hV'_eq t₀ ht₀] at hinv
      have hc : c = 4 * c₂ := by dsimp only [c₂]; ring
      rw [hc] at hinv
      linarith
    exact ⟨fun t ht ↦ (h t ht).2.2.1, c₀, c₁, c₂, hrel, hV_eq⟩
  · rintro ⟨hne, c₀, c₁, c₂, hrel, hVeq⟩
    exact (isVarBVPClearedSolOn_of_eqOn
      ((explicitVarZero_solves_bilinear_ode_iff K c₀ c₁ c₂ T).mpr hrel) hVeq).to_div hne

end CaseZero

end Papers.arxiv_2301_07076

end
