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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2301_07076.FeedbackLinearization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-!
# Explicit Constant-Coefficient Solutions for Positive Cost (`a > 0`)

Formalization of Section 7 Case i (`a > 0`, `\label{aEp}`, `\label{aVp}`, and Riccati formulas
for `(A, B)`) of Olga S. Rozanova and Mikhail V. Inyakin, *Properties of moments of density for
nonlocal mean field game equations with a quadratic cost function* (`arXiv:2301.07076`,
`main.tex`, lines 347–366).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Mean solutions (`\label{aEp}`)**:
  `explicitMeanPos`, `explicitMeanPos_def`, `explicitMeanPos_apply`, `literalMeanPos`,
  `literalMeanPos_def`, `literalMeanPos_apply`, `contDiff_explicitMeanPos`,
  `isMeanODESol_pos_iff`, `explicitMeanPos_solves_ode`, `literalMeanPos_not_solves_ode`.
- **Variance solutions and non-differentiability (`\label{aVp}`)**:
  `explicitVarPos`, `explicitVarPos_def`, `explicitVarPos_apply`, `literalVarPos`,
  `literalVarPos_def`, `literalVarPos_apply`, `literalVarPosPlusSignOnly`,
  `literalVarPosPlusSignOnly_def`, `literalVarPosPlusSignOnly_apply`,
  `explicitVarPos_solves_bilinear_ode`, `explicitVarPos_solves_quotient_ode`,
  `explicitVarPos_nonneg_of_zero_K`, `isVarBVPDivSolOn_pos_iff`,
  `abs_explicitVarPos_continuous`, `exists_zero_explicitVarPos_of_ne_zero`,
  `not_differentiableAt_abs_explicitVarPos_of_eq_zero`,
  `abs_explicitVarPos_solves_div_off_zeros`, `literalVarPos_not_solves_ode`,
  `literalVarPosPlusSignOnly_not_solves_ode`.
- **Riccati `(A, B)`, bounded-exponent condition, and interior singularities**:
  `thetaPos`, `thetaPos_def`, `thetaPos_apply`, `riccatiAPos`, `riccatiAPos_def`,
  `riccatiAPos_apply`, `riccatiAPos_self`, `isRiccatiSolOn_riccatiAPos`, `riccatiBPosRepaired`,
  `riccatiBPosRepaired_def`, `riccatiBPosRepaired_apply`, `riccatiBPosRepaired_self`,
  `hasDerivWithinAt_riccatiBPosRepaired`, `riccatiBPosLiteral`, `riccatiBPosLiteral_def`,
  `riccatiBPosLiteral_apply`, `riccatiBPosLiteral_self`,
  `isQuadAnsatzODERepairedOn_pos_of_poleFree`, `isBoundedRiccatiCond_pos_of_poleFree`,
  `exp_two_mul_riccatiExponent_riccatiAPos`,
  `exists_pole_riccatiAPos_and_contDiffAt_explicitMeanPos`,
  `not_isBoundedRiccatiCond_riccatiAPos_interior_pole`, `riccatiBPosLiteral_not_solves_ode`.

## Source correspondence

- `main.tex`, Section 7 Case i (`a > 0`, lines 347–366,
  `\label{aEp}`, `\label{aVp}`):
  `explicitMeanPos_solves_ode`, `isMeanODESol_pos_iff`, `explicitVarPos_solves_bilinear_ode`,
  `explicitVarPos_solves_quotient_ode`, `isVarBVPDivSolOn_pos_iff`,
  `abs_explicitVarPos_continuous`, `not_differentiableAt_abs_explicitVarPos_of_eq_zero`,
  `riccatiAPos_self`, `isRiccatiSolOn_riccatiAPos`, `riccatiBPosRepaired_self`,
  `hasDerivWithinAt_riccatiBPosRepaired`, `isQuadAnsatzODERepairedOn_pos_of_poleFree`,
  `isBoundedRiccatiCond_pos_of_poleFree`, `exp_two_mul_riccatiExponent_riccatiAPos`,
  `exists_pole_riccatiAPos_and_contDiffAt_explicitMeanPos`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open MeasureTheory Set
open scoped InnerProductSpace

private lemma smul_trig_deriv {ω t : ℝ} :
    HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t ∧
      HasDerivAt (fun s ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
  exact ⟨((Real.hasDerivAt_sin (ω * t)).comp t hlin).congr_deriv (by ring),
    ((Real.hasDerivAt_cos (ω * t)).comp t hlin).congr_deriv (by ring)⟩

private lemma not_isVarBVPSolOn_of_residual_ne {a K V₀ VT T : ℝ} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (V : ℝ → ℝ) {t : ℝ} (ht : t ∈ I) {v' v'' : ℝ → ℝ}
    (h1 : ∀ s ∈ I, HasDerivWithinAt V (v' s) I s) (h2 : HasDerivWithinAt v' (v'' t) I t)
    (hne : 2 * V t * (v'' t + 4 * a * V t) - v' t ^ 2 + K ^ 2 ≠ 0) :
    ¬ IsVarBVPClearedSolOn (fun _ ↦ a) K V₀ VT T I V ∧
      ¬ IsVarBVPDivSolOn (fun _ ↦ a) K V₀ VT T I V := by
  have hnot : ¬ IsVarBVPClearedSolOn (fun _ ↦ a) K V₀ VT T I V := by
    rintro ⟨⟨V', V'', hV⟩, _, _⟩
    have hV' : Set.EqOn v' V' I := fun s hs ↦
      ((h1 s hs).derivWithin (hI s hs)).symm.trans ((hV s hs).1.derivWithin (hI s hs))
    have hV'' : V'' t = v'' t :=
      (((hV t ht).2.1.congr hV' (hV' ht)).derivWithin (hI t ht)).symm.trans
        (h2.derivWithin (hI t ht))
    have heq := (hV t ht).2.2
    rw [← hV' ht, hV''] at heq
    exact hne heq
  exact ⟨hnot, fun hdiv ↦ hnot hdiv.to_cleared⟩

private lemma hasDerivAt_sqrt_const_mul {c t : ℝ} (hct : 0 < c * t) :
    HasDerivAt (fun s ↦ Real.sqrt (c * s)) (c / (2 * Real.sqrt (c * t))) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact ((Real.hasDerivAt_sqrt hct.ne').comp t hlin).congr_deriv (by ring)

private def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    coordCLM n i v = v i := by
  simp [coordCLM, PiLp.inner_apply, EuclideanSpace.single]


private lemma hasDerivWithinAt_coord_of_hasDerivWithinAt {n : ℕ}
    {E : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {t : ℝ}
    (hE : HasDerivWithinAt E v I t) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ E s i) (v i) I t := by
  have hfn : (fun s ↦ E s i) = fun s ↦ coordCLM n i (E s) :=
    funext fun s ↦ (coordCLM_apply i (E s)).symm
  rw [hfn, ← coordCLM_apply i v]
  exact (coordCLM n i).hasFDerivAt.comp_hasDerivWithinAt t hE

/-! ### 1. Section 7 Case i (`a > 0`): Oscillatory solutions and Riccati poles -/

section CasePos

/-- Explicit oscillatory mean trajectory
`sin (√(2 * a) * t) • C₁ + cos (√(2 * a) * t) • C₂ - (2 * a)⁻¹ • b` for scalar parameter
`a : ℝ` and vectors `b C₁ C₂ : EuclideanSpace ℝ (Fin n)`. -/
def explicitMeanPos {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.sin (Real.sqrt (2 * a) * t) • C₁ + Real.cos (Real.sqrt (2 * a) * t) • C₂ - (2 * a)⁻¹ • b

theorem explicitMeanPos_def {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) :
    explicitMeanPos a b C₁ C₂ = fun t ↦
      Real.sin (Real.sqrt (2 * a) * t) • C₁ + Real.cos (Real.sqrt (2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

@[simp, grind =]
theorem explicitMeanPos_apply {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    explicitMeanPos a b C₁ C₂ t =
      Real.sin (Real.sqrt (2 * a) * t) • C₁ + Real.cos (Real.sqrt (2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

/-- Candidate mean expression
`sin (√(2 * t)) • C₁ + cos (√(2 * a) * t) • C₂ - (2 * a)⁻¹ • b` with `t` inside the sine
square root, for `a : ℝ` and `b C₁ C₂ : EuclideanSpace ℝ (Fin n)`. -/
def literalMeanPos {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.sin (Real.sqrt (2 * t)) • C₁ + Real.cos (Real.sqrt (2 * a) * t) • C₂ - (2 * a)⁻¹ • b

theorem literalMeanPos_def {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) :
    literalMeanPos a b C₁ C₂ = fun t ↦
      Real.sin (Real.sqrt (2 * t)) • C₁ + Real.cos (Real.sqrt (2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

@[simp, grind =]
theorem literalMeanPos_apply {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    literalMeanPos a b C₁ C₂ t =
      Real.sin (Real.sqrt (2 * t)) • C₁ + Real.cos (Real.sqrt (2 * a) * t) • C₂ -
        (2 * a)⁻¹ • b :=
  rfl

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`) of `explicitMeanPos a b C₁ C₂`. -/
theorem contDiff_explicitMeanPos {n : ℕ} (a : ℝ) (b C₁ C₂ : EuclideanSpace ℝ (Fin n))
    (k : WithTop ℕ∞) :
    ContDiff ℝ k (explicitMeanPos a b C₁ C₂) := by
  rw [explicitMeanPos_def]
  exact (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)).sub
    contDiff_const

/-- Characterization of global constant-coefficient mean ODE solutions for `0 < a`: `E` solves
`IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b) (E 0) (E T) T Set.univ` iff there exist
`C₁ C₂ : EuclideanSpace ℝ (Fin n)` such that `∀ t : ℝ, E t = explicitMeanPos a b C₁ C₂ t`. -/
theorem isMeanODESol_pos_iff {n : ℕ} {a : ℝ} (b : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) (ha : 0 < a) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b) (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, E t = explicitMeanPos a b C₁ C₂ t := by
  have hb_eq : (fun t : ℝ ↦ b + (0 : ℝ) • E t + (0 : ℝ) • deriv E t) = fun _ ↦ b := by
    ext t; simp
  have hΔ : ODE.dampedDiscriminant 0 (2 * a + 0) < 0 := by
    rw [ODE.dampedDiscriminant_apply]; linarith
  have hω : Real.sqrt (4 * (2 * a + 0) - 0 ^ 2) / 2 = Real.sqrt (2 * a) := by
    rw [add_zero, zero_pow two_ne_zero, sub_zero,
      show (4 : ℝ) * (2 * a) = 2 ^ 2 * (2 * a) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    ring
  rw [← hb_eq, corollary2_underdamped_iff T E hΔ]
  constructor <;> rintro ⟨C₁, C₂, hE⟩ <;> refine ⟨C₂, C₁, fun t ↦ ?_⟩ <;> have ht := hE t
  · rw [hω] at ht
    simp only [neg_zero, zero_div, zero_mul, Real.exp_zero, one_smul, add_zero] at ht
    rw [ht, explicitMeanPos_apply]
    module
  · rw [hω]
    simp only [neg_zero, zero_div, zero_mul, Real.exp_zero, one_smul, add_zero]
    rw [ht, explicitMeanPos_apply]
    module

/-- For `0 < a`, `explicitMeanPos a b C₁ C₂` solves the global constant-coefficient mean BVP
`IsMeanBVPSolOn` on `Set.univ` with its own endpoint values at `0` and `T`. -/
theorem explicitMeanPos_solves_ode {n : ℕ} {a : ℝ} (b C₁ C₂ : EuclideanSpace ℝ (Fin n))
    (T : ℝ) (ha : 0 < a) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b)
      (explicitMeanPos a b C₁ C₂ 0) (explicitMeanPos a b C₁ C₂ T) T Set.univ
      (explicitMeanPos a b C₁ C₂) :=
  (isMeanODESol_pos_iff b T (explicitMeanPos a b C₁ C₂) ha).mpr ⟨C₁, C₂, fun _ ↦ rfl⟩

/-- Counterexample showing that `literalMeanPos` fails `IsMeanBVPSolOn` on `Set.Icc 0 1` when
`0 < n`, `a = 1 / 2`, `b = 0`, `C₁ = EuclideanSpace.single ⟨0, hn⟩ 1`, and `C₂ = 0`. -/
theorem literalMeanPos_not_solves_ode {n : ℕ} (hn : 0 < n) (T : ℝ) :
    let C₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    ¬ IsMeanBVPSolOn (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0)
        (literalMeanPos (1 / 2) 0 C₁ 0 0) (literalMeanPos (1 / 2) 0 C₁ 0 T) T (Set.Icc 0 1)
        (literalMeanPos (1 / 2) 0 C₁ 0) := by
  intro C₁ hsol
  have hsub := hsol.mono (Set.Ioo_subset_Icc_self : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc 0 1)
  let v' : ℝ → ℝ := fun s ↦ Real.cos (Real.sqrt (2 * s)) * (Real.sqrt (2 * s))⁻¹
  let v'' : ℝ → ℝ := fun s ↦
    -(Real.sin (Real.sqrt (2 * s)) * ((Real.sqrt (2 * s))⁻¹) ^ 2) -
      Real.cos (Real.sqrt (2 * s)) * ((Real.sqrt (2 * s)) ^ 3)⁻¹
  have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ literalMeanPos (1 / 2) 0 C₁ 0 τ ⟨0, hn⟩)
        (v' s) (Set.Ioo 0 1) s := fun s hs ↦ by
    have hs2 : 0 < 2 * s := by linarith [hs.1]
    have hsin : HasDerivAt (fun τ ↦ Real.sin (Real.sqrt (2 * τ))) (v' s) s := by
      have hsq := hasDerivAt_sqrt_const_mul hs2
      refine ((Real.hasDerivAt_sin (Real.sqrt (2 * s))).comp s hsq).congr_deriv ?_
      dsimp only [v']
      field_simp [(Real.sqrt_pos.mpr hs2).ne']
    have hfun : (fun τ ↦ literalMeanPos (1 / 2) 0 C₁ 0 τ ⟨0, hn⟩) =
        fun τ ↦ Real.sin (Real.sqrt (2 * τ)) := funext fun τ ↦ by
      simp [C₁, EuclideanSpace.single]
    rw [hfun]
    exact hsin.hasDerivWithinAt
  have h2 : HasDerivWithinAt v' (v'' (1 / 2)) (Set.Ioo 0 1) (1 / 2) := by
    have ht : 0 < (2 : ℝ) * (1 / 2) := by norm_num
    have hsq := hasDerivAt_sqrt_const_mul ht
    have hne : Real.sqrt (2 * (1 / 2)) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hcos : HasDerivAt (fun τ ↦ Real.cos (Real.sqrt (2 * τ)))
        (-Real.sin (Real.sqrt (2 * (1 / 2))) * (2 / (2 * Real.sqrt (2 * (1 / 2))))) (1 / 2) :=
      (Real.hasDerivAt_cos _).comp (1 / 2) hsq
    have hinv : HasDerivAt (fun τ ↦ (Real.sqrt (2 * τ))⁻¹)
        (-(2 / (2 * Real.sqrt (2 * (1 / 2)))) / Real.sqrt (2 * (1 / 2)) ^ 2) (1 / 2) :=
      hsq.inv hne
    refine (hcos.mul hinv).hasDerivWithinAt.congr_deriv ?_
    dsimp only [v'']
    field_simp [hne]
    ring
  have hne : v'' (1 / 2) + 2 * (1 / 2 : ℝ) * literalMeanPos (1 / 2) 0 C₁ 0 (1 / 2) ⟨0, hn⟩ +
      (0 : EuclideanSpace ℝ (Fin n)) ⟨0, hn⟩ ≠ 0 := by
    have hcos1 : 0 < Real.cos 1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have h1eq : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simp only [v'', literalMeanPos_apply, C₁, h1eq, Real.sqrt_one, one_pow, inv_one, mul_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      EuclideanSpace.single, PiLp.single_apply, ite_true, mul_zero, add_zero, sub_zero]
    linarith
  exact not_isMeanBVPSolOn_of_coord0_secondDeriv_ne hn (1 / 2) 0 _ _ T (uniqueDiffOn_Ioo 0 1)
    _ (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) h1 h2 hne hsub

/-- Explicit constant-coefficient variance trajectory
`sgn * (1 / a) * √(a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)) + C₁ * sin (2 * √(2 * a) * t) +`
`C₂ * cos (2 * √(2 * a) * t)` for real parameters `sgn`, `a`, `K`, `C₁`, `C₂`, and time `t`. -/
def explicitVarPos (sgn a K C₁ C₂ t : ℝ) : ℝ :=
  sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)) +
    C₁ * Real.sin (2 * Real.sqrt (2 * a) * t) + C₂ * Real.cos (2 * Real.sqrt (2 * a) * t)

theorem explicitVarPos_def (sgn a K C₁ C₂ : ℝ) :
    explicitVarPos sgn a K C₁ C₂ = fun t ↦
      sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)) +
        C₁ * Real.sin (2 * Real.sqrt (2 * a) * t) + C₂ * Real.cos (2 * Real.sqrt (2 * a) * t) :=
  rfl

@[simp, grind =]
theorem explicitVarPos_apply (sgn a K C₁ C₂ t : ℝ) :
    explicitVarPos sgn a K C₁ C₂ t =
      sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)) +
        C₁ * Real.sin (2 * Real.sqrt (2 * a) * t) + C₂ * Real.cos (2 * Real.sqrt (2 * a) * t) :=
  rfl

/-- Candidate variance expression
`sgn * (1 / a) * √(a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) + C₁ * sin (2 * √(2 * a * t)) +`
`C₂ * cos (2 * √(2 * a * t))`, with `+ K ^ 2 / 8` inside the radical and `t` inside the
trigonometric square root. -/
def literalVarPos (sgn a K C₁ C₂ t : ℝ) : ℝ :=
  sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) +
    C₁ * Real.sin (2 * Real.sqrt (2 * a * t)) + C₂ * Real.cos (2 * Real.sqrt (2 * a * t))

theorem literalVarPos_def (sgn a K C₁ C₂ : ℝ) :
    literalVarPos sgn a K C₁ C₂ = fun t ↦
      sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) +
        C₁ * Real.sin (2 * Real.sqrt (2 * a * t)) + C₂ * Real.cos (2 * Real.sqrt (2 * a * t)) :=
  rfl

@[simp, grind =]
theorem literalVarPos_apply (sgn a K C₁ C₂ t : ℝ) :
    literalVarPos sgn a K C₁ C₂ t =
      sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) +
        C₁ * Real.sin (2 * Real.sqrt (2 * a * t)) + C₂ * Real.cos (2 * Real.sqrt (2 * a * t)) :=
  rfl

/-- Candidate variance expression
`sgn * (1 / a) * √(a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) + C₁ * sin (2 * √(2 * a) * t) +`
`C₂ * cos (2 * √(2 * a) * t)`, pairing the frequency `2 * √(2 * a)` with `+ K ^ 2 / 8` under the
radical. -/
def literalVarPosPlusSignOnly (sgn a K C₁ C₂ t : ℝ) : ℝ :=
  sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) +
    C₁ * Real.sin (2 * Real.sqrt (2 * a) * t) + C₂ * Real.cos (2 * Real.sqrt (2 * a) * t)

theorem literalVarPosPlusSignOnly_def (sgn a K C₁ C₂ : ℝ) :
    literalVarPosPlusSignOnly sgn a K C₁ C₂ = fun t ↦
      sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) +
        C₁ * Real.sin (2 * Real.sqrt (2 * a) * t) + C₂ * Real.cos (2 * Real.sqrt (2 * a) * t) :=
  rfl

@[simp, grind =]
theorem literalVarPosPlusSignOnly_apply (sgn a K C₁ C₂ t : ℝ) :
    literalVarPosPlusSignOnly sgn a K C₁ C₂ t =
      sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a + K ^ 2 / 8)) +
        C₁ * Real.sin (2 * Real.sqrt (2 * a) * t) + C₂ * Real.cos (2 * Real.sqrt (2 * a) * t) :=
  rfl

/-- `explicitVarPos sgn a K C₁ C₂` solves the cleared bilinear variance ODE on `ℝ` whenever
`sgn = ±1`, `0 < a`, and `0 ≤ a * ((C₁² + C₂²) * a - K² / 8)`. -/
theorem explicitVarPos_solves_bilinear_ode {sgn a K C₁ C₂ : ℝ} (T : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (ha : 0 < a)
    (hdisc : 0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)) :
    IsVarBVPClearedSolOn (fun _ ↦ a) K
      (explicitVarPos sgn a K C₁ C₂ 0) (explicitVarPos sgn a K C₁ C₂ T) T Set.univ
      (explicitVarPos sgn a K C₁ C₂) := by
  let ω := 2 * Real.sqrt (2 * a)
  let c₀ := sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8))
  let V' : ℝ → ℝ := fun t ↦ ω * (C₁ * Real.cos (ω * t) - C₂ * Real.sin (ω * t))
  let V'' : ℝ → ℝ := fun t ↦ -(ω ^ 2) * (C₁ * Real.sin (ω * t) + C₂ * Real.cos (ω * t))
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hc₀sq : c₀ ^ 2 = C₁ ^ 2 + C₂ ^ 2 - K ^ 2 / (8 * a) := by
    dsimp only [c₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt hdisc, hsgn2]
    field_simp [ha.ne']
  have hωsq : ω ^ 2 = 8 * a := by
    dsimp only [ω]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨⟨V', V'', fun t _ ↦ ⟨?_, ?_, ?_⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have htr := @smul_trig_deriv ω t
    have hfn : explicitVarPos sgn a K C₁ C₂ =
        fun s ↦ c₀ + C₁ * Real.sin (ω * s) + C₂ * Real.cos (ω * s) := funext fun s ↦ rfl
    rw [hfn]
    refine (((hasDerivAt_const t c₀).add (htr.1.const_mul C₁)).add
      (htr.2.const_mul C₂)).hasDerivWithinAt.congr_deriv ?_
    ring
  · have htr := @smul_trig_deriv ω t
    refine (((htr.2.const_mul C₁).sub (htr.1.const_mul C₂)).const_mul
      ω).hasDerivWithinAt.congr_deriv ?_
    dsimp only [V'']
    ring
  · have htrig := Real.sin_sq_add_cos_sq (ω * t)
    change 2 * (c₀ + C₁ * Real.sin (ω * t) + C₂ * Real.cos (ω * t)) *
        (V'' t + 4 * a * (c₀ + C₁ * Real.sin (ω * t) + C₂ * Real.cos (ω * t))) -
        V' t ^ 2 + K ^ 2 = 0
    have hV'eq : V' t = ω * (C₁ * Real.cos (ω * t) - C₂ * Real.sin (ω * t)) := rfl
    have hV''eq : V'' t = -(ω ^ 2) * (C₁ * Real.sin (ω * t) + C₂ * Real.cos (ω * t)) := rfl
    rw [hV'eq, hV''eq]
    have h1 : 8 * a * c₀ ^ 2 = 8 * a * (C₁ ^ 2 + C₂ ^ 2) - K ^ 2 := by
      have h' := congrArg (fun x ↦ 8 * a * x) hc₀sq
      field_simp [ha.ne'] at h' ⊢
      linarith
    set st := Real.sin (ω * t)
    set ct := Real.cos (ω * t)
    calc 2 * (c₀ + C₁ * st + C₂ * ct) *
          (-(ω ^ 2) * (C₁ * st + C₂ * ct) + 4 * a * (c₀ + C₁ * st + C₂ * ct)) -
          (ω * (C₁ * ct - C₂ * st)) ^ 2 + K ^ 2
        = 2 * (c₀ + C₁ * st + C₂ * ct) *
            (-(8 * a) * (C₁ * st + C₂ * ct) + 4 * a * (c₀ + C₁ * st + C₂ * ct)) -
            (8 * a) * (C₁ * ct - C₂ * st) ^ 2 + K ^ 2 := by
          rw [mul_pow (ω), hωsq]
      _ = 8 * a * c₀ ^ 2 - 8 * a * (C₁ ^ 2 + C₂ ^ 2) * (st ^ 2 + ct ^ 2) + K ^ 2 := by ring
      _ = 0 := by rw [htrig, mul_one]; linarith

/-- Whenever `sgn = ±1`, `0 < a`, `0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)`, and
`explicitVarPos sgn a K C₁ C₂` does not vanish on `I`, it solves `IsVarBVPDivSolOn` on `I`. -/
theorem explicitVarPos_solves_quotient_ode {sgn a K C₁ C₂ T : ℝ} {I : Set ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (ha : 0 < a)
    (hdisc : 0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8))
    (hne : ∀ t ∈ I, explicitVarPos sgn a K C₁ C₂ t ≠ 0) :
    IsVarBVPDivSolOn (fun _ ↦ a) K
      (explicitVarPos sgn a K C₁ C₂ 0) (explicitVarPos sgn a K C₁ C₂ T) T I
      (explicitVarPos sgn a K C₁ C₂) :=
  ((explicitVarPos_solves_bilinear_ode T hsgn ha hdisc).mono (Set.subset_univ I)).to_div hne

/-- When `K = 0` and `0 < a`, choosing `sgn = 1` keeps `explicitVarPos 1 a 0 C₁ C₂ t ≥ 0` for
all `t : ℝ`. -/
theorem explicitVarPos_nonneg_of_zero_K {a C₁ C₂ t : ℝ} (ha : 0 < a) :
    0 ≤ explicitVarPos 1 a 0 C₁ C₂ t := by
  rw [explicitVarPos_apply, one_mul, zero_pow two_ne_zero, zero_div, sub_zero,
    show a * ((C₁ ^ 2 + C₂ ^ 2) * a) = (C₁ ^ 2 + C₂ ^ 2) * a ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le, one_div, mul_comm _ a, ← mul_assoc,
    inv_mul_cancel₀ ha.ne', one_mul]
  set S := C₁ * Real.sin (2 * Real.sqrt (2 * a) * t) + C₂ * Real.cos (2 * Real.sqrt (2 * a) * t)
  have hsq : S ^ 2 ≤ C₁ ^ 2 + C₂ ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq (2 * Real.sqrt (2 * a) * t)
    nlinarith [sq_nonneg (C₁ * Real.cos (2 * Real.sqrt (2 * a) * t) -
      C₂ * Real.sin (2 * Real.sqrt (2 * a) * t))]
  have hle : -S ≤ Real.sqrt (C₁ ^ 2 + C₂ ^ 2) :=
    (le_abs_self (-S)).trans (by rw [abs_neg]; exact Real.abs_le_sqrt hsq)
  linarith

/-- Complete characterization of solutions to `IsVarBVPDivSolOn` on a nonempty convex set `I ⊆ ℝ`
for `0 < a`: `V` solves `IsVarBVPDivSolOn (fun _ ↦ a) K (V 0) (V T) T I V` iff `V` is nonzero on
`I` and agrees on `I` with `explicitVarPos sgn a K C₁ C₂` for some `sgn = ±1` and real
`C₁`, `C₂` satisfying `0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)`. -/
theorem isVarBVPDivSolOn_pos_iff {a K T : ℝ} {I : Set ℝ}
    (ha : 0 < a) (hI : Convex ℝ I) (hIne : I.Nonempty) (V : ℝ → ℝ) :
    IsVarBVPDivSolOn (fun _ ↦ a) K (V 0) (V T) T I V ↔
      (∀ t ∈ I, V t ≠ 0) ∧
        ∃ sgn C₁ C₂ : ℝ, (sgn = 1 ∨ sgn = -1) ∧
          0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8) ∧
          ∀ t ∈ I, V t = explicitVarPos sgn a K C₁ C₂ t := by
  constructor
  · intro hV
    obtain ⟨t₀, ht₀⟩ := hIne
    obtain ⟨V', V'', c, h⟩ := varDiv_invariant_eq_const hI ht₀ hV
    let ω := 2 * Real.sqrt (2 * a)
    have hω : 0 < ω := by positivity
    have hωsq : ω ^ 2 = 8 * a := by
      dsimp only [ω]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    let c₀ := c / (16 * a)
    let u : ℝ → ℝ := fun t ↦ V t - c₀
    let Afun : ℝ → ℝ := fun t ↦ u t * Real.cos (ω * t) - (V' t / ω) * Real.sin (ω * t)
    let Bfun : ℝ → ℝ := fun t ↦ u t * Real.sin (ω * t) + (V' t / ω) * Real.cos (ω * t)
    have hA_d : ∀ t ∈ I, HasDerivWithinAt Afun 0 I t := fun t ht ↦ by
      obtain ⟨hd1, hd2, _, _, h2nd⟩ := h t ht
      have htr := @smul_trig_deriv ω t
      have hdu : HasDerivWithinAt u (V' t) I t := hd1.sub_const c₀
      refine ((hdu.mul htr.2.hasDerivWithinAt).sub
        ((hd2.div_const ω).mul htr.1.hasDerivWithinAt)).congr_deriv ?_
      have heq : V'' t = -(ω ^ 2) * u t := by
        dsimp only [u, c₀]
        rw [hωsq]
        field_simp [ha.ne']
        linarith
      rw [heq]
      field_simp [hω.ne']
      ring
    have hB_d : ∀ t ∈ I, HasDerivWithinAt Bfun 0 I t := fun t ht ↦ by
      obtain ⟨hd1, hd2, _, _, h2nd⟩ := h t ht
      have htr := @smul_trig_deriv ω t
      have hdu : HasDerivWithinAt u (V' t) I t := hd1.sub_const c₀
      refine ((hdu.mul htr.1.hasDerivWithinAt).add
        ((hd2.div_const ω).mul htr.2.hasDerivWithinAt)).congr_deriv ?_
      have heq : V'' t = -(ω ^ 2) * u t := by
        dsimp only [u, c₀]
        rw [hωsq]
        field_simp [ha.ne']
        linarith
      rw [heq]
      field_simp [hω.ne']
      ring
    let C₁ := Bfun t₀
    let C₂ := Afun t₀
    have hu_eq : ∀ t ∈ I, u t = C₁ * Real.sin (ω * t) + C₂ * Real.cos (ω * t) := fun t ht ↦ by
      have hA_bd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hA_d (C := 0)
        (fun _ _ ↦ norm_zero.le) ht₀ ht
      have hB_bd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hB_d (C := 0)
        (fun _ _ ↦ norm_zero.le) ht₀ ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hA_bd hB_bd
      have htrig := Real.sin_sq_add_cos_sq (ω * t)
      calc u t = u t * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by rw [htrig, mul_one]
        _ = Bfun t * Real.sin (ω * t) + Afun t * Real.cos (ω * t) := by
          dsimp only [Afun, Bfun]; ring
        _ = C₁ * Real.sin (ω * t) + C₂ * Real.cos (ω * t) := by rw [hB_bd, hA_bd]
    have hc₀sq : c₀ ^ 2 = C₁ ^ 2 + C₂ ^ 2 - K ^ 2 / (8 * a) := by
      obtain ⟨_, _, _, hinv, _⟩ := h t₀ ht₀
      have hCsq : C₁ ^ 2 + C₂ ^ 2 = u t₀ ^ 2 + (V' t₀ / ω) ^ 2 := by
        have htrig := Real.sin_sq_add_cos_sq (ω * t₀)
        calc C₁ ^ 2 + C₂ ^ 2 = Bfun t₀ ^ 2 + Afun t₀ ^ 2 := rfl
          _ = (u t₀ ^ 2 + (V' t₀ / ω) ^ 2) * (Real.sin (ω * t₀) ^ 2 + Real.cos (ω * t₀) ^ 2) := by
            dsimp only [Afun, Bfun]; ring
          _ = u t₀ ^ 2 + (V' t₀ / ω) ^ 2 := by rw [htrig, mul_one]
      have hc_eq : c = 16 * a * c₀ := by dsimp only [c₀]; field_simp [ha.ne']
      have hV0 : V t₀ = u t₀ + c₀ := by dsimp only [u]; ring
      rw [hc_eq, hV0] at hinv
      have hsub : V' t₀ ^ 2 + 8 * a * u t₀ ^ 2 - K ^ 2 = 8 * a * c₀ ^ 2 := by linarith
      rw [hCsq, div_pow (V' t₀) ω, hωsq]
      field_simp [ha.ne']
      linarith
    have hdisc : 0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8) := by
      have hnn : 0 ≤ c₀ ^ 2 := sq_nonneg c₀
      rw [hc₀sq] at hnn
      have hmul := mul_nonneg (mul_pos (sq_pos_of_pos ha) ha).le hnn
      have : a ^ 2 * (C₁ ^ 2 + C₂ ^ 2 - K ^ 2 / (8 * a)) =
          a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8) := by
        field_simp [ha.ne']
      nlinarith
    let r := (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8))
    have hrsq : c₀ ^ 2 = r ^ 2 := by
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt hdisc, hc₀sq]
      field_simp [ha.ne']
    refine ⟨fun t ht ↦ (h t ht).2.2.1, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrsq with hc₀ | hc₀
    · refine ⟨1, C₁, C₂, Or.inl rfl, hdisc, fun t ht ↦ ?_⟩
      have hut := hu_eq t ht
      dsimp only [u] at hut
      rw [explicitVarPos_apply, one_mul]
      dsimp only [r] at hc₀
      linarith
    · refine ⟨-1, C₁, C₂, Or.inr rfl, hdisc, fun t ht ↦ ?_⟩
      have hut := hu_eq t ht
      dsimp only [u] at hut
      rw [explicitVarPos_apply]
      dsimp only [r] at hc₀
      linarith
  · rintro ⟨hne, sgn, C₁, C₂, hsgn, hdisc, hVeq⟩
    exact (isVarBVPClearedSolOn_of_eqOn
      (explicitVarPos_solves_bilinear_ode T hsgn ha hdisc) hVeq).to_div hne

/-- Continuity of `t ↦ |explicitVarPos sgn a K C₁ C₂ t|` on `ℝ`. -/
theorem abs_explicitVarPos_continuous (sgn a K C₁ C₂ : ℝ) :
    Continuous (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) :=
  ((continuous_const.add (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).abs

/-- When `K ≠ 0`, `0 < a`, `sgn = ±1`, and the discriminant is nonnegative,
`explicitVarPos sgn a K C₁ C₂` attains the value `0` at some `t₀ : ℝ`. -/
theorem exists_zero_explicitVarPos_of_ne_zero {sgn a K C₁ C₂ : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (ha : 0 < a) (hK : K ≠ 0)
    (hdisc : 0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)) :
    ∃ t₀ : ℝ, explicitVarPos sgn a K C₁ C₂ t₀ = 0 := by
  let ω := 2 * Real.sqrt (2 * a)
  have hω : 0 < ω := by positivity
  let c₀ := sgn * (1 / a) * Real.sqrt (a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8))
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hc₀sq : c₀ ^ 2 = C₁ ^ 2 + C₂ ^ 2 - K ^ 2 / (8 * a) := by
    dsimp only [c₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt hdisc, hsgn2]
    field_simp [ha.ne']
  have hK2 : 0 < K ^ 2 / (8 * a) := div_pos (sq_pos_iff.mpr hK) (by positivity)
  have hR2 : 0 < C₁ ^ 2 + C₂ ^ 2 := by nlinarith [sq_nonneg c₀]
  let R := Real.sqrt (C₁ ^ 2 + C₂ ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  have hRsq : R ^ 2 = C₁ ^ 2 + C₂ ^ 2 := Real.sq_sqrt hR2.le
  have hc₀_lt : |c₀| < R := by
    rw [← Real.sqrt_sq_eq_abs c₀]
    exact Real.sqrt_lt_sqrt (sq_nonneg c₀) (by linarith)
  have hbd : C₂ / R ∈ Set.Icc (-1 : ℝ) 1 := by
    have hle : |C₂| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs C₂]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg C₁])
    rw [abs_le] at hle
    exact ⟨by rw [le_div_iff₀ hR]; linarith, by rw [div_le_iff₀ hR]; linarith⟩
  let θ := Real.arccos (C₂ / R)
  let θ₁ := if 0 ≤ C₁ then θ else -θ
  have hcos : Real.cos θ₁ = C₂ / R := by
    dsimp only [θ₁, θ]
    split_ifs <;> simp [Real.cos_neg, Real.cos_arccos hbd.1 hbd.2]
  have hsin : Real.sin θ₁ = C₁ / R := by
    have h1 : 1 - (C₂ / R) ^ 2 = (C₁ / R) ^ 2 := by
      field_simp [hR.ne']
      linarith [hRsq]
    dsimp only [θ₁, θ]
    split_ifs with hC₁
    · rw [Real.sin_arccos, h1, Real.sqrt_sq (div_nonneg hC₁ hR.le)]
    · rw [Real.sin_neg, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs,
        abs_of_neg (div_neg_of_neg_of_pos (lt_of_not_ge hC₁) hR), neg_neg]
  let t₁ := θ₁ / ω
  let t₂ := (θ₁ + Real.pi) / ω
  have ht₁_pos : 0 < explicitVarPos sgn a K C₁ C₂ t₁ := by
    rw [explicitVarPos_apply]
    change c₀ + C₁ * Real.sin (ω * (θ₁ / ω)) + C₂ * Real.cos (ω * (θ₁ / ω)) > 0
    rw [mul_div_cancel₀ _ hω.ne', hsin, hcos]
    have hval : C₁ * (C₁ / R) + C₂ * (C₂ / R) = R := by
      field_simp [hR.ne']; exact hRsq.symm
    linarith [abs_lt.mp hc₀_lt]
  have ht₂_neg : explicitVarPos sgn a K C₁ C₂ t₂ < 0 := by
    rw [explicitVarPos_apply]
    change c₀ + C₁ * Real.sin (ω * ((θ₁ + Real.pi) / ω)) +
      C₂ * Real.cos (ω * ((θ₁ + Real.pi) / ω)) < 0
    rw [mul_div_cancel₀ _ hω.ne', Real.sin_add_pi, Real.cos_add_pi, hsin, hcos]
    have hval : C₁ * -(C₁ / R) + C₂ * -(C₂ / R) = -R := by
      field_simp [hR.ne']; linarith [hRsq]
    linarith [abs_lt.mp hc₀_lt]
  have hcont : Continuous (explicitVarPos sgn a K C₁ C₂) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  rcases le_total t₁ t₂ with hle | hle
  · obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' hle hcont.continuousOn
      ⟨ht₂_neg.le, ht₁_pos.le⟩
    exact ⟨t₀, ht₀⟩
  · obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc hle hcont.continuousOn
      ⟨ht₂_neg.le, ht₁_pos.le⟩
    exact ⟨t₀, ht₀⟩

/-- Non-differentiability of `t ↦ |explicitVarPos sgn a K C₁ C₂ t|` at any zero `t₀` when
`sgn = ±1`, `0 < a`, `K ≠ 0`, and `0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)`. -/
theorem not_differentiableAt_abs_explicitVarPos_of_eq_zero {sgn a K C₁ C₂ t₀ : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (ha : 0 < a) (hK : K ≠ 0)
    (hdisc : 0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8))
    (ht₀ : explicitVarPos sgn a K C₁ C₂ t₀ = 0) :
    ¬ DifferentiableAt ℝ (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) t₀ := by
  intro hdiff
  obtain ⟨⟨V', V'', h⟩, _, _⟩ :=
    isVarBVPClearedSolOn_iff.mp (explicitVarPos_solves_bilinear_ode 0 hsgn ha hdisc)
  obtain ⟨hd1, _, heq⟩ := h t₀ (Set.mem_univ t₀)
  rw [hasDerivWithinAt_univ] at hd1
  rw [ht₀, mul_zero, zero_mul, zero_sub] at heq
  have hV'2 : V' t₀ ^ 2 = K ^ 2 := by linarith
  have hV'ne : V' t₀ ≠ 0 := fun h0 ↦ hK
    (by rw [h0, zero_pow two_ne_zero] at hV'2; exact sq_eq_zero_iff.mp hV'2.symm)
  let L := deriv (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) t₀
  have hL : HasDerivAt (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) L t₀ := hdiff.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope.mp hL
  have hsl_f := hasDerivAt_iff_tendsto_slope.mp hd1
  have hsub1 : Set.Ioi t₀ ⊆ {t₀}ᶜ := fun _ (h : t₀ < _) ↦ ne_of_gt h
  have hsub2 : Set.Iio t₀ ⊆ {t₀}ᶜ := fun _ (h : _ < t₀) ↦ ne_of_lt h
  have hpos_lim : Filter.Tendsto (slope (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) t₀)
      (nhdsWithin t₀ (Set.Ioi t₀)) (nhds |V' t₀|) := by
    have hcongr : slope (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) t₀ =ᶠ[nhdsWithin t₀ (Set.Ioi t₀)]
        fun t ↦ |slope (explicitVarPos sgn a K C₁ C₂) t₀ t| :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t₀ < t) ↦ by
        simp only [slope_def_field, ht₀, sub_zero, abs_zero, abs_div,
          abs_of_pos (sub_pos.mpr ht)]
    exact (hsl_f.mono_left (nhdsWithin_mono t₀ hsub1)).abs.congr' hcongr.symm
  have hneg_lim : Filter.Tendsto (slope (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) t₀)
      (nhdsWithin t₀ (Set.Iio t₀)) (nhds (-|V' t₀|)) := by
    have hcongr : slope (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) t₀ =ᶠ[nhdsWithin t₀ (Set.Iio t₀)]
        fun t ↦ -|slope (explicitVarPos sgn a K C₁ C₂) t₀ t| :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t < t₀) ↦ by
        have hlt : t - t₀ < 0 := sub_neg.mpr ht
        simp only [slope_def_field, ht₀, sub_zero, abs_zero, abs_div, abs_of_neg hlt, div_neg,
          neg_neg]
    exact (hsl_f.mono_left (nhdsWithin_mono t₀ hsub2)).abs.neg.congr' hcongr.symm
  have hL1 : L = |V' t₀| :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono t₀ hsub1)) hpos_lim
  have hL2 : L = -|V' t₀| :=
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono t₀ hsub2)) hneg_lim
  have habs0 : |V' t₀| = 0 := by linarith
  exact hV'ne (abs_eq_zero.mp habs0)

/-- Away from its zeros, `|explicitVarPos sgn a K C₁ C₂|` solves the divided variance ODE
`IsVarBVPDivSolOn` on `{t : ℝ | explicitVarPos sgn a K C₁ C₂ t ≠ 0}`. -/
theorem abs_explicitVarPos_solves_div_off_zeros {sgn a K C₁ C₂ T : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (ha : 0 < a)
    (hdisc : 0 ≤ a * ((C₁ ^ 2 + C₂ ^ 2) * a - K ^ 2 / 8)) :
    IsVarBVPDivSolOn (fun _ ↦ a) K
      |explicitVarPos sgn a K C₁ C₂ 0| |explicitVarPos sgn a K C₁ C₂ T| T
      {t : ℝ | explicitVarPos sgn a K C₁ C₂ t ≠ 0}
      (fun t ↦ |explicitVarPos sgn a K C₁ C₂ t|) := by
  let V := explicitVarPos sgn a K C₁ C₂
  obtain ⟨⟨V', V'', hV⟩, _, _⟩ :=
    isVarBVPClearedSolOn_iff.mp (explicitVarPos_solves_bilinear_ode T hsgn ha hdisc)
  let W' : ℝ → ℝ := fun t ↦ if 0 < V t then V' t else -V' t
  let W'' : ℝ → ℝ := fun t ↦ if 0 < V t then V'' t else -V'' t
  have hcontV : Continuous V :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hcl : IsVarBVPClearedSolOn (fun _ ↦ a) K |V 0| |V T| T {t | V t ≠ 0} (fun t ↦ |V t|) := by
    refine ⟨⟨W', W'', fun t (ht : V t ≠ 0) ↦ ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    obtain ⟨hd1, hd2, heq⟩ := hV t (Set.mem_univ t)
    rw [hasDerivWithinAt_univ] at hd1 hd2
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hev : ∀ᶠ s in nhds t, V s < 0 := (isOpen_Iio.preimage hcontV).mem_nhds hneg
      have hW't : W' t = -V' t := by simp [W', not_lt_of_gt hneg]
      have hW''t : W'' t = -V'' t := by simp [W'', not_lt_of_gt hneg]
      have hdW1 : HasDerivAt (fun s ↦ |V s|) (W' t) t := by
        rw [hW't]
        exact hd1.neg.congr_of_eventuallyEq (hev.mono fun s hs ↦ abs_of_neg hs)
      have hdW2 : HasDerivAt W' (W'' t) t := by
        rw [hW''t]
        exact hd2.neg.congr_of_eventuallyEq (hev.mono fun s hs ↦ by simp [W', not_lt_of_gt hs])
      refine ⟨hdW1.hasDerivWithinAt, hdW2.hasDerivWithinAt, ?_⟩
      dsimp only
      rw [abs_of_neg hneg, hW't, hW''t]
      linear_combination heq
    · have hev : ∀ᶠ s in nhds t, 0 < V s := (isOpen_Ioi.preimage hcontV).mem_nhds hpos
      have hW't : W' t = V' t := by simp [W', hpos]
      have hW''t : W'' t = V'' t := by simp [W'', hpos]
      have hdW1 : HasDerivAt (fun s ↦ |V s|) (W' t) t := by
        rw [hW't]
        exact hd1.congr_of_eventuallyEq (hev.mono fun s hs ↦ abs_of_pos hs)
      have hdW2 : HasDerivAt W' (W'' t) t := by
        rw [hW''t]
        exact hd2.congr_of_eventuallyEq (hev.mono fun s hs ↦ by simp [W', hs])
      refine ⟨hdW1.hasDerivWithinAt, hdW2.hasDerivWithinAt, ?_⟩
      dsimp only
      rw [abs_of_pos hpos, hW't, hW''t]
      exact heq
  exact hcl.to_div fun _ ht ↦ abs_ne_zero.mpr ht

/-- Counterexample showing that `literalVarPos 1 (1 / 2) 0 1 0` (at `a = 1 / 2`, `K = 0`,
`C₁ = 1`, `C₂ = 0`) solves neither `IsVarBVPClearedSolOn` nor `IsVarBVPDivSolOn` on
`Set.Icc 0 1`. -/
theorem literalVarPos_not_solves_ode (T : ℝ) :
    ¬ IsVarBVPClearedSolOn (fun _ ↦ (1 / 2 : ℝ)) 0
        (literalVarPos 1 (1 / 2) 0 1 0 0) (literalVarPos 1 (1 / 2) 0 1 0 T) T (Set.Icc 0 1)
        (literalVarPos 1 (1 / 2) 0 1 0) ∧
      ¬ IsVarBVPDivSolOn (fun _ ↦ (1 / 2 : ℝ)) 0
        (literalVarPos 1 (1 / 2) 0 1 0 0) (literalVarPos 1 (1 / 2) 0 1 0 T) T (Set.Icc 0 1)
        (literalVarPos 1 (1 / 2) 0 1 0) := by
  let v' : ℝ → ℝ := fun s ↦ Real.cos (2 * Real.sqrt s) / Real.sqrt s
  let v'' : ℝ → ℝ := fun s ↦
    -(Real.sin (2 * Real.sqrt s) / s) - Real.cos (2 * Real.sqrt s) / (2 * s * Real.sqrt s)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfn : literalVarPos 1 (1 / 2) 0 1 0 = fun τ ↦ 1 + Real.sin (2 * Real.sqrt τ) :=
    funext fun τ ↦ by
      simp only [literalVarPos_apply, one_pow, zero_pow two_ne_zero, zero_div, add_zero, zero_mul]
      norm_num [show (2 : ℝ) * (1 / 2) * τ = τ by ring,
        show (1 / 2 : ℝ) * ((1 + 0) * (1 / 2) - 0) = (1 / 2) ^ 2 by norm_num, hsqrt4]
  have h1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (literalVarPos 1 (1 / 2) 0 1 0) (v' s) (Set.Ioo 0 1) s := fun s hs ↦ by
    have hs1 : 0 < (1 : ℝ) * s := by linarith [hs.1]
    have hsq := hasDerivAt_sqrt_const_mul hs1
    have h2sq : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) (1 / Real.sqrt s) s := by
      have h1' : HasDerivAt (fun τ ↦ 2 * Real.sqrt (1 * τ)) (2 * (1 / (2 * Real.sqrt (1 * s)))) s :=
        hsq.const_mul 2
      simp only [one_mul] at h1'
      exact h1'.congr_deriv (by field_simp [(Real.sqrt_pos.mpr hs.1).ne'])
    rw [hfn]
    refine (((Real.hasDerivAt_sin (2 * Real.sqrt s)).comp s h2sq).const_add
      1).hasDerivWithinAt.congr_deriv ?_
    dsimp only [v']; ring
  have hrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : HasDerivWithinAt v' (v'' (1 / 4)) (Set.Ioo 0 1) (1 / 4) := by
    have ht : 0 < (1 : ℝ) * (1 / 4) := by norm_num
    have hsq : HasDerivAt Real.sqrt 1 (1 / 4) := by
      have h0 := hasDerivAt_sqrt_const_mul ht
      simp only [one_mul, hrt] at h0
      exact h0.congr_deriv (by norm_num)
    have h2sq : HasDerivAt (fun τ ↦ 2 * Real.sqrt τ) 2 (1 / 4) :=
      (hsq.const_mul 2).congr_deriv (by norm_num)
    have hcos : HasDerivAt (fun τ ↦ Real.cos (2 * Real.sqrt τ)) (-2 * Real.sin 1) (1 / 4) := by
      refine ((Real.hasDerivAt_cos (2 * Real.sqrt (1 / 4))).comp (1 / 4) h2sq).congr_deriv ?_
      norm_num [hrt]; ring
    refine (hcos.div hsq (by rw [hrt]; norm_num)).hasDerivWithinAt.congr_deriv ?_
    dsimp only [v'']
    norm_num [hrt]; ring
  have hne : 2 * literalVarPos 1 (1 / 2) 0 1 0 (1 / 4) *
      (v'' (1 / 4) + 4 * (1 / 2 : ℝ) * literalVarPos 1 (1 / 2) 0 1 0 (1 / 4)) -
      v' (1 / 4) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    have hcos1 : 0 < Real.cos 1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hlit : literalVarPos 1 (1 / 2) 0 1 0 (1 / 4) = 1 + Real.sin 1 := by
      rw [hfn]; norm_num [hrt]
    have hv' : v' (1 / 4) = 2 * Real.cos 1 := by dsimp only [v']; norm_num [hrt]; ring
    have hv'' : v'' (1 / 4) = -4 * Real.sin 1 - 4 * Real.cos 1 := by
      dsimp only [v'']; norm_num [hrt]; ring
    rw [hlit, hv', hv'']
    have hid : 2 * (1 + Real.sin 1) *
          (-4 * Real.sin 1 - 4 * Real.cos 1 + 4 * (1 / 2) * (1 + Real.sin 1)) -
        (2 * Real.cos 1) ^ 2 + 0 ^ 2 =
        4 * (1 - Real.sin 1 ^ 2 - Real.cos 1 ^ 2) - 8 * (1 + Real.sin 1) * Real.cos 1 := by ring
    rw [hid, show 1 - Real.sin 1 ^ 2 - Real.cos 1 ^ 2 = 0 by linarith [Real.sin_sq_add_cos_sq 1]]
    nlinarith
  have ⟨hnot1, hnot2⟩ := not_isVarBVPSolOn_of_residual_ne (uniqueDiffOn_Ioo 0 1)
    (literalVarPos 1 (1 / 2) 0 1 0) (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1) h1 h2 hne
    (V₀ := literalVarPos 1 (1 / 2) 0 1 0 0) (VT := literalVarPos 1 (1 / 2) 0 1 0 T) (T := T)
  exact ⟨fun h ↦ hnot1 (h.mono Set.Ioo_subset_Icc_self),
    fun h ↦ hnot2 (h.mono Set.Ioo_subset_Icc_self)⟩

/-- Counterexample showing that `literalVarPosPlusSignOnly 1 1 1 0 0` (at `sgn = 1`, `a = 1`,
`K = 1`, `C₁ = C₂ = 0`) solves neither `IsVarBVPClearedSolOn` nor `IsVarBVPDivSolOn` on
`Set.Icc 0 1`. -/
theorem literalVarPosPlusSignOnly_not_solves_ode (T : ℝ) :
    ¬ IsVarBVPClearedSolOn (fun _ ↦ (1 : ℝ)) 1
        (literalVarPosPlusSignOnly 1 1 1 0 0 0) (literalVarPosPlusSignOnly 1 1 1 0 0 T) T
        (Set.Icc 0 1) (literalVarPosPlusSignOnly 1 1 1 0 0) ∧
      ¬ IsVarBVPDivSolOn (fun _ ↦ (1 : ℝ)) 1
        (literalVarPosPlusSignOnly 1 1 1 0 0 0) (literalVarPosPlusSignOnly 1 1 1 0 0 T) T
        (Set.Icc 0 1) (literalVarPosPlusSignOnly 1 1 1 0 0) := by
  have hconst : literalVarPosPlusSignOnly 1 1 1 0 0 = fun _ ↦ Real.sqrt (1 / 8) :=
    funext fun τ ↦ by simp [literalVarPosPlusSignOnly_apply]
  have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (literalVarPosPlusSignOnly 1 1 1 0 0) 0 (Set.Icc 0 1) s := fun s _ ↦ by
    rw [hconst]; exact hasDerivWithinAt_const s (Set.Icc 0 1) _
  have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc 0 1) (1 / 2) :=
    hasDerivWithinAt_const (1 / 2) (Set.Icc 0 1) (0 : ℝ)
  have hne : 2 * literalVarPosPlusSignOnly 1 1 1 0 0 (1 / 2) *
      ((0 : ℝ) + 4 * 1 * literalVarPosPlusSignOnly 1 1 1 0 0 (1 / 2)) - 0 ^ 2 + 1 ^ 2 ≠ 0 := by
    rw [hconst]
    have hsq : Real.sqrt (1 / 8 : ℝ) ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
    linarith
  exact not_isVarBVPSolOn_of_residual_ne (uniqueDiffOn_Icc zero_lt_one)
    (literalVarPosPlusSignOnly 1 1 1 0 0) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (v'' := fun _ ↦ (0 : ℝ)) h1 h2 hne (T := T)

/-- Auxiliary angle `θ(t, T) = arctan (√(2 / a) * A_T) + √(2 a) * (T - t)` for `a > 0`. -/
def thetaPos (a AT T t : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (2 / a) * AT) + Real.sqrt (2 * a) * (T - t)

theorem thetaPos_def (a AT T : ℝ) :
    thetaPos a AT T = fun t ↦
      Real.arctan (Real.sqrt (2 / a) * AT) + Real.sqrt (2 * a) * (T - t) :=
  rfl

@[simp, grind =]
theorem thetaPos_apply (a AT T t : ℝ) :
    thetaPos a AT T t =
      Real.arctan (Real.sqrt (2 / a) * AT) + Real.sqrt (2 * a) * (T - t) :=
  rfl

/-- Explicit Riccati scalar coefficient `√(a / 2) * tan (thetaPos a AT T t)` for terminal value
`AT` at time `T` and positive cost parameter `a`. -/
def riccatiAPos (a AT T t : ℝ) : ℝ :=
  Real.sqrt (a / 2) * Real.tan (thetaPos a AT T t)

theorem riccatiAPos_def (a AT T : ℝ) :
    riccatiAPos a AT T = fun t ↦ Real.sqrt (a / 2) * Real.tan (thetaPos a AT T t) :=
  rfl

@[simp, grind =]
theorem riccatiAPos_apply (a AT T t : ℝ) :
    riccatiAPos a AT T t = Real.sqrt (a / 2) * Real.tan (thetaPos a AT T t) :=
  rfl

/-- Terminal value `riccatiAPos a AT T T = AT` whenever `0 < a`. -/
theorem riccatiAPos_self {a : ℝ} (ha : 0 < a) (AT T : ℝ) :
    riccatiAPos a AT T T = AT := by
  rw [riccatiAPos_apply, thetaPos_apply, sub_self, mul_zero, add_zero, Real.tan_arctan,
    ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  have h1 : a / 2 * (2 / a) = 1 := by field_simp [ha.ne']
  rw [h1, Real.sqrt_one, one_mul]

private lemma hasDerivAt_thetaPos (a AT T t : ℝ) :
    HasDerivAt (thetaPos a AT T) (-Real.sqrt (2 * a)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * a) * (T - s)) (-Real.sqrt (2 * a)) t := by
    simpa using ((hasDerivAt_id' t).const_sub T).const_mul (Real.sqrt (2 * a))
  exact (hlin.const_add _).congr_deriv (by ring)

/-- Whenever `0 < a` and `Real.cos (thetaPos a AT T t) ≠ 0` on `S`, `riccatiAPos a AT T` solves
the scalar Riccati ODE `A' = -a - 2 * A ^ 2` on `S`. -/
theorem isRiccatiSolOn_riccatiAPos {a AT T : ℝ} {S : Set ℝ} (ha : 0 < a)
    (hcos : ∀ t ∈ S, Real.cos (thetaPos a AT T t) ≠ 0) :
    ODE.IsRiccatiSolOn (fun _ ↦ -a) (fun _ ↦ 0) (fun _ ↦ -2) (riccatiAPos a AT T) S := by
  rw [ODE.isRiccatiSolOn_iff]
  intro t ht
  have htan := (Real.hasDerivAt_tan (hcos t ht)).comp t (hasDerivAt_thetaPos a AT T t)
  have hA := (htan.const_mul (Real.sqrt (a / 2))).hasDerivWithinAt (s := S)
  refine hA.congr_deriv ?_
  rw [riccatiAPos_apply, Real.tan_eq_sin_div_cos]
  set s2 := Real.sqrt (a / 2)
  set s2a := Real.sqrt (2 * a)
  set ct := Real.cos (thetaPos a AT T t)
  set st := Real.sin (thetaPos a AT T t)
  have hrt : s2 * s2a = a := by
    dsimp only [s2, s2a]
    rw [← Real.sqrt_mul (by positivity), show a / 2 * (2 * a) = a ^ 2 by ring, Real.sqrt_sq ha.le]
  have hrt2 : s2 ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
  have htrig := Real.sin_sq_add_cos_sq (thetaPos a AT T t)
  have hct : ct ≠ 0 := hcos t ht
  field_simp [hct]
  linear_combination -hrt + a * htrig + 2 * st ^ 2 * hrt2

/-- Explicit vector Riccati coefficient
`-(lam • jumpFirstMoment p) + (tan θ / √(2 * a)) • b +`
`(√(a * (a + 2 * AT ^ 2)) * cos θ)⁻¹ • (a • (BT + lam • jumpFirstMoment p) - AT • b)` with
`θ = thetaPos a AT T t`, matching the nonlocal vector Riccati ODE and terminal value `BT`. -/
def riccatiBPosRepaired {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  -(lam • jumpFirstMoment p) +
    (Real.tan (thetaPos a AT T t) / Real.sqrt (2 * a)) • b +
    ((Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T t))⁻¹) •
      (a • (BT + lam • jumpFirstMoment p) - AT • b)

theorem riccatiBPosRepaired_def {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    riccatiBPosRepaired a AT BT T b p lam = fun t ↦
      -(lam • jumpFirstMoment p) +
        (Real.tan (thetaPos a AT T t) / Real.sqrt (2 * a)) • b +
        ((Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T t))⁻¹) •
          (a • (BT + lam • jumpFirstMoment p) - AT • b) :=
  rfl

@[simp, grind =]
theorem riccatiBPosRepaired_apply {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam t : ℝ) :
    riccatiBPosRepaired a AT BT T b p lam t =
      -(lam • jumpFirstMoment p) +
        (Real.tan (thetaPos a AT T t) / Real.sqrt (2 * a)) • b +
        ((Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T t))⁻¹) •
          (a • (BT + lam • jumpFirstMoment p) - AT • b) :=
  rfl

private lemma tan_thetaPos_self_div_sqrt {a : ℝ} (ha : 0 < a) (AT T : ℝ) :
    Real.tan (thetaPos a AT T T) / Real.sqrt (2 * a) = AT / a := by
  rw [thetaPos_apply, sub_self, mul_zero, add_zero, Real.tan_arctan, mul_div_right_comm,
    ← Real.sqrt_div (by positivity)]
  have h1 : 2 / a / (2 * a) = a⁻¹ ^ 2 := by field_simp [ha.ne']
  rw [h1, Real.sqrt_sq (inv_pos.mpr ha).le]
  ring

private lemma sqrt_mul_cos_thetaPos_self {a : ℝ} (ha : 0 < a) (AT T : ℝ) :
    Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T T) = a := by
  have hpos1 : 0 < Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T T) := by
    refine mul_pos (Real.sqrt_pos.mpr (by positivity)) ?_
    rw [thetaPos_apply, sub_self, mul_zero, add_zero, Real.cos_arctan]
    positivity
  have hsq : (Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T T)) ^ 2 = a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), thetaPos_apply, sub_self, mul_zero, add_zero,
      Real.cos_arctan, one_div, inv_pow, Real.sq_sqrt (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [ha.ne']
  exact (sq_eq_sq₀ hpos1.le ha.le).mp hsq

/-- Terminal condition `riccatiBPosRepaired a AT BT T b p lam T = BT` when `0 < a`. -/
theorem riccatiBPosRepaired_self {n : ℕ} {a : ℝ} (ha : 0 < a) (AT : ℝ)
    (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    riccatiBPosRepaired a AT BT T b p lam T = BT := by
  rw [riccatiBPosRepaired_apply, tan_thetaPos_self_div_sqrt ha AT T,
    sqrt_mul_cos_thetaPos_self ha AT T]
  simp only [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  module

/-- Derivative identity for `riccatiBPosRepaired`: when `0 < a` and `cos (thetaPos a AT T t) ≠ 0`
on `S`, `riccatiBPosRepaired` satisfies
`B' = (-2 * A) • B - (2 * lam * A) • jumpFirstMoment p - b` on `S`. -/
theorem hasDerivWithinAt_riccatiBPosRepaired {n : ℕ} {a AT : ℝ}
    (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) {S : Set ℝ} (ha : 0 < a)
    (hcos : ∀ t ∈ S, Real.cos (thetaPos a AT T t) ≠ 0) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (riccatiBPosRepaired a AT BT T b p lam)
      ((-2 * riccatiAPos a AT T t) • riccatiBPosRepaired a AT BT T b p lam t -
        (2 * lam * riccatiAPos a AT T t) • jumpFirstMoment p - b) S t := by
  have hθ := hasDerivAt_thetaPos a AT T t
  have hcos_t : Real.cos (thetaPos a AT T t) ≠ 0 := hcos t ht
  have hsq2a : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc_pos : 0 < Real.sqrt (a * (a + 2 * AT ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  have h2s : 2 * Real.sqrt (a / 2) = Real.sqrt (2 * a) :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring) |>.symm
  have h1 : HasDerivAt (fun s ↦ Real.tan (thetaPos a AT T s) / Real.sqrt (2 * a))
      (-(Real.cos (thetaPos a AT T t) ^ 2)⁻¹) t := by
    refine (((Real.hasDerivAt_tan hcos_t).comp t hθ).div_const _).congr_deriv ?_
    set s2a := Real.sqrt (2 * a)
    set ct := Real.cos (thetaPos a AT T t)
    field_simp [hcos_t, hsq2a]
  have h2 : HasDerivAt (fun s ↦ (Real.sqrt (a * (a + 2 * AT ^ 2)) *
      Real.cos (thetaPos a AT T s))⁻¹)
      ((-2 * riccatiAPos a AT T t) *
        (Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T t))⁻¹) t := by
    have hdcos : HasDerivAt (fun s ↦ Real.sqrt (a * (a + 2 * AT ^ 2)) *
        Real.cos (thetaPos a AT T s))
        (Real.sqrt (a * (a + 2 * AT ^ 2)) *
          (-Real.sin (thetaPos a AT T t) * (-Real.sqrt (2 * a)))) t :=
      ((Real.hasDerivAt_cos _).comp t hθ).const_mul _
    refine (hdcos.inv (mul_ne_zero hc_pos.ne' hcos_t)).congr_deriv ?_
    rw [riccatiAPos_apply, Real.tan_eq_sin_div_cos]
    set s2 := Real.sqrt (a / 2)
    set s2a := Real.sqrt (2 * a)
    set sc := Real.sqrt (a * (a + 2 * AT ^ 2))
    set ct := Real.cos (thetaPos a AT T t)
    set st := Real.sin (thetaPos a AT T t)
    have h2s' : 2 * s2 = s2a := h2s
    field_simp [hc_pos.ne', hcos_t]
    linear_combination st * h2s'
  have htot := (((hasDerivAt_const t (-(lam • jumpFirstMoment p))).add
    (h1.smul_const b)).add (h2.smul_const (a • (BT + lam • jumpFirstMoment p) - AT • b)))
  refine htot.hasDerivWithinAt.congr_deriv ?_
  rw [riccatiBPosRepaired_apply, riccatiAPos_apply, Real.tan_eq_sin_div_cos]
  have hcoef : -(Real.cos (thetaPos a AT T t) ^ 2)⁻¹ =
      (-2 * (Real.sqrt (a / 2) * (Real.sin (thetaPos a AT T t) / Real.cos (thetaPos a AT T t)))) *
        (Real.sin (thetaPos a AT T t) / Real.cos (thetaPos a AT T t) / Real.sqrt (2 * a)) - 1 := by
    have htrig := Real.sin_sq_add_cos_sq (thetaPos a AT T t)
    set s2 := Real.sqrt (a / 2)
    set s2a := Real.sqrt (2 * a)
    set ct := Real.cos (thetaPos a AT T t)
    set st := Real.sin (thetaPos a AT T t)
    have h2s' : 2 * s2 = s2a := h2s
    field_simp [hcos_t, hsq2a]
    linear_combination s2a * htrig + st ^ 2 * h2s'
  rw [zero_add, hcoef]
  simp only [sub_smul, one_smul, smul_add, smul_neg, smul_smul]
  module

/-- Candidate vector Riccati expression
`-(tan θ / √(2 * a)) • b + (√(a * (a + 2 * AT ^ 2)) * cos θ)⁻¹ • (AT • b + a • BT)` with
`θ = thetaPos a AT T t`, without the nonlocal `jumpFirstMoment p` shift and with negated `b`
tangent term. -/
def riccatiBPosLiteral {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  -(Real.tan (thetaPos a AT T t) / Real.sqrt (2 * a)) • b +
    ((Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T t))⁻¹) •
      (AT • b + a • BT)

theorem riccatiBPosLiteral_def {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    riccatiBPosLiteral a AT BT T b = fun t ↦
      -(Real.tan (thetaPos a AT T t) / Real.sqrt (2 * a)) • b +
        ((Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T t))⁻¹) •
          (AT • b + a • BT) :=
  rfl

@[simp, grind =]
theorem riccatiBPosLiteral_apply {n : ℕ} (a AT : ℝ) (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    riccatiBPosLiteral a AT BT T b t =
      -(Real.tan (thetaPos a AT T t) / Real.sqrt (2 * a)) • b +
        ((Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (thetaPos a AT T t))⁻¹) •
          (AT • b + a • BT) :=
  rfl

/-- Terminal condition `riccatiBPosLiteral a AT BT T b T = BT` when `0 < a`. -/
theorem riccatiBPosLiteral_self {n : ℕ} {a : ℝ} (ha : 0 < a) (AT : ℝ)
    (BT : EuclideanSpace ℝ (Fin n)) (T : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    riccatiBPosLiteral a AT BT T b T = BT := by
  rw [riccatiBPosLiteral_apply, tan_thetaPos_self_div_sqrt ha AT T,
    sqrt_mul_cos_thetaPos_self ha AT T]
  simp only [smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  module

/-- On any order-connected set `I` containing `T` where `c` is continuous and
`Real.cos (thetaPos a AT T t) ≠ 0`, when `0 < a`, `riccatiAPos a AT T` and
`riccatiBPosRepaired a AT BT T b p lam` extend with an integral `C : ℝ → ℝ` to a solution of
`IsQuadAnsatzODERepairedOn`. -/
theorem isQuadAnsatzODERepairedOn_pos_of_poleFree {n : ℕ} {a AT : ℝ}
    (BT : EuclideanSpace ℝ (Fin n)) (CT : ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam T : ℝ) {I : Set ℝ}
    (ha : 0 < a) (hI : I.OrdConnected) (hTI : T ∈ I) (hc : ContinuousOn c I)
    (hcos : ∀ t ∈ I, Real.cos (thetaPos a AT T t) ≠ 0) :
    ∃ C : ℝ → ℝ, IsQuadAnsatzODERepairedOn (fun _ ↦ a) (fun _ ↦ b) c AT BT CT p δ lam T I
      (riccatiAPos a AT T) (riccatiBPosRepaired a AT BT T b p lam) C := by
  let A := riccatiAPos a AT T
  let B := riccatiBPosRepaired a AT BT T b p lam
  let rhs : ℝ → ℝ := fun t ↦ -1 / 2 * ‖B t‖ ^ 2 - (n : ℝ) * δ ^ 2 * A t -
    lam * (jumpSecondMoment p * A t + ⟪jumpFirstMoment p, B t⟫_ℝ) - c t
  have hA_ric : ODE.IsRiccatiSolOn (fun _ ↦ -a) (fun _ ↦ 0) (fun _ ↦ -2) A I :=
    isRiccatiSolOn_riccatiAPos ha hcos
  have hB_der : ∀ t ∈ I, HasDerivWithinAt B
      ((-2 * A t) • B t - (2 * lam * A t) • jumpFirstMoment p - b) I t :=
    fun t ht ↦ hasDerivWithinAt_riccatiBPosRepaired BT T b p lam ha hcos ht
  have hrhs_cont : ContinuousOn rhs I := by
    have hA_cont : ContinuousOn A I := hA_ric.continuousOn
    have hB_cont : ContinuousOn B I := fun t ht ↦ (hB_der t ht).continuousWithinAt
    exact (((continuousOn_const.mul (hB_cont.norm.pow 2)).sub
      (continuousOn_const.mul hA_cont)).sub (continuousOn_const.mul
      ((continuousOn_const.mul hA_cont).add (continuousOn_const.inner hB_cont)))).sub hc
  refine ⟨fun t ↦ CT + ∫ s in T..t, rhs s, ?_⟩
  rw [isQuadAnsatzODERepairedOn_iff]
  refine ⟨hA_ric, hB_der, fun t ht ↦ ?_, fun _ ↦
    ⟨riccatiAPos_self ha AT T, riccatiBPosRepaired_self ha AT BT T b p lam, by simp⟩⟩
  simpa [rhs, A, B] using
    (hasDerivWithinAt_integral_of_ordConnected hI hrhs_cont hTI ht).const_add CT

/-- For `a = 1 / 2`, `AT = 0`, and `T = Real.pi`, there exists an interior point
`t₀ ∈ Set.Ioo 0 Real.pi` at which `riccatiAPos (1 / 2) 0 Real.pi` is discontinuous (since
`Real.cos (thetaPos (1 / 2) 0 Real.pi t₀) = 0`), while `explicitMeanPos (1 / 2) b C₁ C₂` remains
`ContDiffAt ℝ k` at `t₀` and solves `IsMeanBVPSolOn` globally on `Set.univ`. -/
theorem exists_pole_riccatiAPos_and_contDiffAt_explicitMeanPos {n : ℕ}
    (b C₁ C₂ : EuclideanSpace ℝ (Fin n)) (k : WithTop ℕ∞) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) Real.pi,
      Real.cos (thetaPos (1 / 2) 0 Real.pi t₀) = 0 ∧
      ¬ ContinuousAt (riccatiAPos (1 / 2) 0 Real.pi) t₀ ∧
      ContDiffAt ℝ k (explicitMeanPos (1 / 2) b C₁ C₂) t₀ ∧
      IsMeanBVPSolOn (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ b)
        (explicitMeanPos (1 / 2) b C₁ C₂ 0) (explicitMeanPos (1 / 2) b C₁ C₂ Real.pi)
        Real.pi Set.univ (explicitMeanPos (1 / 2) b C₁ C₂) := by
  refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, ?_,
    (contDiff_explicitMeanPos (1 / 2) b C₁ C₂ k).contDiffAt,
    explicitMeanPos_solves_ode b C₁ C₂ Real.pi (by norm_num)⟩
  · have hθ : thetaPos (1 / 2) 0 Real.pi (Real.pi / 2) = Real.pi / 2 := by
      simp [thetaPos_apply]; ring
    rw [hθ, Real.cos_pi_div_two]
  · intro hcont
    have hθ_cont : Continuous (thetaPos (1 / 2) 0 Real.pi) :=
      continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
    have hprod_cont : ContinuousAt
        (fun t ↦ riccatiAPos (1 / 2) 0 Real.pi t *
          Real.cos (thetaPos (1 / 2) 0 Real.pi t)) (Real.pi / 2) :=
      hcont.mul (Real.continuous_cos.comp hθ_cont).continuousAt
    have hlim1 : Filter.Tendsto
        (fun t ↦ riccatiAPos (1 / 2) 0 Real.pi t * Real.cos (thetaPos (1 / 2) 0 Real.pi t))
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
      have h0 : riccatiAPos (1 / 2) 0 Real.pi (Real.pi / 2) *
          Real.cos (thetaPos (1 / 2) 0 Real.pi (Real.pi / 2)) = 0 := by
        have hθ : thetaPos (1 / 2) 0 Real.pi (Real.pi / 2) = Real.pi / 2 := by
          simp [thetaPos_apply]; ring
        rw [hθ, Real.cos_pi_div_two, mul_zero]
      have hlim := hprod_cont.continuousWithinAt.tendsto
        (s := Set.Iio (Real.pi / 2))
      rwa [h0] at hlim
    have hlim2 : Filter.Tendsto
        (fun t ↦ riccatiAPos (1 / 2) 0 Real.pi t * Real.cos (thetaPos (1 / 2) 0 Real.pi t))
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (1 / 2)) := by
      have hcongr : (fun t ↦ riccatiAPos (1 / 2) 0 Real.pi t *
          Real.cos (thetaPos (1 / 2) 0 Real.pi t)) =ᶠ[nhdsWithin (Real.pi / 2)
          (Set.Iio (Real.pi / 2))]
          fun t ↦ (1 / 2 : ℝ) * Real.sin (thetaPos (1 / 2) 0 Real.pi t) := by
        refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2))
          fun t ht ↦ ?_
        have hθ_mem : thetaPos (1 / 2) 0 Real.pi t ∈ Set.Ioo (Real.pi / 2) Real.pi := by
          simp only [thetaPos_apply, mul_zero, Real.arctan_zero, zero_add,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul, Set.mem_Ioo]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hcos_ne : Real.cos (thetaPos (1 / 2) 0 Real.pi t) ≠ 0 :=
          (Real.cos_neg_of_pi_div_two_lt_of_lt hθ_mem.1 (by linarith [hθ_mem.2, Real.pi_pos])).ne
        dsimp only
        rw [riccatiAPos_apply, Real.tan_eq_sin_div_cos,
          show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        field_simp [hcos_ne]
      have hsin_lim : Filter.Tendsto
          (fun t ↦ (1 / 2 : ℝ) * Real.sin (thetaPos (1 / 2) 0 Real.pi t))
          (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (1 / 2)) := by
        have hval : (1 / 2 : ℝ) * Real.sin (thetaPos (1 / 2) 0 Real.pi (Real.pi / 2)) = 1 / 2 := by
          have hθ : thetaPos (1 / 2) 0 Real.pi (Real.pi / 2) = Real.pi / 2 := by
            simp [thetaPos_apply]; ring
          rw [hθ, Real.sin_pi_div_two, mul_one]
        have hcont_f : Continuous (fun t ↦ (1 / 2 : ℝ) * Real.sin (thetaPos (1 / 2) 0 Real.pi t)) :=
          continuous_const.mul (Real.continuous_sin.comp hθ_cont)
        have hcont_at := hcont_f.continuousAt.mono_left
          (nhdsWithin_le_nhds : nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) ≤ _)
        dsimp only at hcont_at
        rwa [hval] at hcont_at
      exact hsin_lim.congr' hcongr.symm
    have hcontr := tendsto_nhds_unique hlim1 hlim2
    norm_num at hcontr

/-- Counterexample showing that for `0 < n`, on `Set.Icc 0 (Real.pi / 4)` with `a = 1 / 2`,
`AT = BT = CT = 0`, `b = EuclideanSpace.single ⟨0, hn⟩ 1`, `c = 0`, `δ = 1`, `lam = 0`,
`T = Real.pi / 4`, and `p = TauCeti.heatKernel (1 / 2)`, the pair `riccatiAPos (1 / 2) 0 T` and
`riccatiBPosLiteral (1 / 2) 0 0 T b` fails `IsQuadAnsatzODERepairedOn` for every `C`. -/
theorem riccatiBPosLiteral_not_solves_ode {n : ℕ} (hn : 0 < n) :
    let b : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let p : EuclideanSpace ℝ (Fin n) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    ∀ C : ℝ → ℝ,
      ¬ IsQuadAnsatzODERepairedOn (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ b) 0 0 0 0 p 1 0
          (Real.pi / 4) (Set.Icc 0 (Real.pi / 4))
          (riccatiAPos (1 / 2) 0 (Real.pi / 4))
          (riccatiBPosLiteral (1 / 2) 0 0 (Real.pi / 4) b) C := by
  intro b p C hAB
  obtain ⟨_, hB_der, _, _⟩ := isQuadAnsatzODERepairedOn_iff.mp hAB
  let T := Real.pi / 4
  have hT_mem : T ∈ Set.Icc 0 T := ⟨by positivity, le_rfl⟩
  have hUI : UniqueDiffWithinAt ℝ (Set.Icc 0 T) T :=
    uniqueDiffOn_Icc (by positivity : (0 : ℝ) < T) T hT_mem
  let i₀ : Fin n := ⟨0, hn⟩
  have hder_ode := hasDerivWithinAt_coord_of_hasDerivWithinAt (hB_der T hT_mem) i₀
  have hθT : thetaPos (1 / 2) 0 T T = 0 := by simp [thetaPos_apply]
  have hAT : riccatiAPos (1 / 2) 0 T T = 0 := riccatiAPos_self (by norm_num) 0 T
  have hBT : riccatiBPosLiteral (1 / 2) 0 0 T b T = 0 :=
    riccatiBPosLiteral_self (by norm_num) 0 0 T b
  have hder_lit : HasDerivAt (fun s ↦ riccatiBPosLiteral (1 / 2) 0 0 T b s i₀) 1 T := by
    have hθ := hasDerivAt_thetaPos (1 / 2) 0 T T
    have hcos : Real.cos (thetaPos (1 / 2) 0 T T) ≠ 0 := by rw [hθT, Real.cos_zero]; norm_num
    have htan := (Real.hasDerivAt_tan hcos).comp T hθ
    have hfun : (fun s ↦ riccatiBPosLiteral (1 / 2) 0 0 T b s i₀) =
        fun s ↦ -Real.tan (thetaPos (1 / 2) 0 T s) := funext fun s ↦ by
      simp [riccatiBPosLiteral_apply, b, i₀, EuclideanSpace.single]
    rw [hfun]
    refine htan.neg.congr_deriv ?_
    rw [hθT, Real.cos_zero]
    norm_num
  have heq := (hder_ode.derivWithin hUI).symm.trans
    ((hder_lit.hasDerivWithinAt (s := Set.Icc 0 T)).derivWithin hUI)
  change ((-2 * riccatiAPos (1 / 2) 0 T T) • riccatiBPosLiteral (1 / 2) 0 0 T b T -
      (2 * 0 * riccatiAPos (1 / 2) 0 T T) • jumpFirstMoment p - b) i₀ = 1 at heq
  rw [hAT, hBT] at heq
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, mul_zero, zero_sub,
    b, i₀, EuclideanSpace.single, PiLp.single_apply, ite_true] at heq
  norm_num at heq

/-- In the pole-free regime (`0 < a`, `0 ≤ T`, and `Real.cos (thetaPos a AT T t) ≠ 0` on
`Set.Icc 0 T`), the pair `(riccatiAPos a AT T, riccatiBPosRepaired a AT BT T b p lam)` satisfies
`IsBoundedRiccatiCond` on `[0, T]`. -/
theorem isBoundedRiccatiCond_pos_of_poleFree {n : ℕ} {a AT : ℝ}
    (BT : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) {T : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (hcos : ∀ t ∈ Set.Icc 0 T, Real.cos (thetaPos a AT T t) ≠ 0) :
    IsBoundedRiccatiCond (riccatiAPos a AT T) (riccatiBPosRepaired a AT BT T b p lam) T := by
  have hA : ContinuousOn (riccatiAPos a AT T) (Set.Icc 0 T) :=
    (isRiccatiSolOn_riccatiAPos ha hcos).continuousOn
  have hB : ContinuousOn (riccatiBPosRepaired a AT BT T b p lam) (Set.Icc 0 T) :=
    fun t ht ↦ (hasDerivWithinAt_riccatiBPosRepaired BT T b p lam ha hcos ht).continuousWithinAt
  exact isBoundedRiccatiCond_of_continuousOn hT hA hB

/-- On any interval `[η, T]` (`η ≤ T`) with `0 < a` where `0 < Real.cos (thetaPos a AT T τ)` holds
for all `τ ∈ Set.Icc η T`, the exponential Riccati factor equals the cosine ratio
`Real.cos (thetaPos a AT T T) / Real.cos (thetaPos a AT T η)`. -/
theorem exp_two_mul_riccatiExponent_riccatiAPos {a AT T η : ℝ} (ha : 0 < a) (hηT : η ≤ T)
    (hcos : ∀ τ ∈ Set.Icc η T, 0 < Real.cos (thetaPos a AT T τ)) :
    Real.exp (2 * riccatiExponent (riccatiAPos a AT T) T η) =
      Real.cos (thetaPos a AT T T) / Real.cos (thetaPos a AT T η) := by
  let f : ℝ → ℝ := fun τ ↦ Real.log (Real.cos (thetaPos a AT T τ))
  have hθ_cont : Continuous (thetaPos a AT T) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hf_cont : ContinuousOn f (Set.Icc η T) :=
    ContinuousOn.log (Real.continuous_cos.comp hθ_cont).continuousOn
      fun τ hτ ↦ (hcos τ hτ).ne'
  have h2s : 2 * Real.sqrt (a / 2) = Real.sqrt (2 * a) :=
    ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)).symm
  have hf_deriv : ∀ τ ∈ Set.Ioo η T,
      HasDerivAt f (2 * riccatiAPos a AT T τ) τ := fun τ hτ ↦ by
    have hτ_cc : τ ∈ Set.Icc η T := Set.Ioo_subset_Icc_self hτ
    have hcos_ne : Real.cos (thetaPos a AT T τ) ≠ 0 := (hcos τ hτ_cc).ne'
    have hdc := (Real.hasDerivAt_cos (thetaPos a AT T τ)).comp τ (hasDerivAt_thetaPos a AT T τ)
    refine ((Real.hasDerivAt_log hcos_ne).comp τ hdc).congr_deriv ?_
    rw [riccatiAPos_apply, Real.tan_eq_sin_div_cos]
    set s2 := Real.sqrt (a / 2)
    set s2a := Real.sqrt (2 * a)
    set ct := Real.cos (thetaPos a AT T τ)
    set st := Real.sin (thetaPos a AT T τ)
    have h2s' : 2 * s2 = s2a := h2s
    field_simp [hcos_ne]
    linear_combination -st * h2s'
  have hA_cont : ContinuousOn (fun τ ↦ 2 * riccatiAPos a AT T τ) (Set.Icc η T) :=
    continuousOn_const.mul
      (isRiccatiSolOn_riccatiAPos ha fun τ hτ ↦ (hcos τ hτ).ne').continuousOn
  have hint : ∫ τ in η..T, 2 * riccatiAPos a AT T τ = f T - f η :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hηT hf_cont hf_deriv
      (hA_cont.intervalIntegrable_of_Icc hηT)
  have h2int : 2 * riccatiExponent (riccatiAPos a AT T) T η = f T - f η := by
    rw [riccatiExponent_apply, ← intervalIntegral.integral_const_mul, hint]
  have hT_pos : 0 < Real.cos (thetaPos a AT T T) := hcos T ⟨hηT, le_rfl⟩
  have hη_pos : 0 < Real.cos (thetaPos a AT T η) := hcos η ⟨le_rfl, hηT⟩
  rw [h2int, ← Real.log_div hT_pos.ne' hη_pos.ne', Real.exp_log (div_pos hT_pos hη_pos)]

private lemma not_intervalIntegrable_of_tendsto_integral_right_atTop {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (htend : Filter.Tendsto (fun η ↦ ∫ τ in η..b, f τ)
      (nhdsWithin a (Set.Ioi a)) Filter.atTop) :
    ¬ IntervalIntegrable f volume a b := by
  intro hint
  have hint_on : IntegrableOn f (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hint
  have hprim : ContinuousOn (fun η ↦ ∫ τ in a..η, f τ) (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval hint_on
  have hcont : ContinuousOn (fun η ↦ (∫ τ in a..b, f τ) - ∫ τ in a..η, f τ) (Set.Icc a b) :=
    continuousOn_const.sub hprim
  have hca : Filter.Tendsto (fun η ↦ (∫ τ in a..b, f τ) - ∫ τ in a..η, f τ)
      (nhdsWithin a (Set.Ioi a)) (nhds ((∫ τ in a..b, f τ) - ∫ τ in a..a, f τ)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact (hcont a ⟨le_rfl, hab.le⟩).mono Set.Ioo_subset_Icc_self
  have heq : (fun η ↦ (∫ τ in a..b, f τ) - ∫ τ in a..η, f τ) =ᶠ[nhdsWithin a (Set.Ioi a)]
      fun η ↦ ∫ τ in η..b, f τ := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun η hη ↦ ?_
    have hsub : Set.uIcc a η ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hη.1.le, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc_right hη.2.le
    exact intervalIntegral.integral_interval_sub_left hint (hint.mono_set hsub)
  exact not_tendsto_nhds_of_tendsto_atTop htend _ (hca.congr' heq)

private lemma cos_pi_sub_pos {τ : ℝ} (h1 : Real.pi / 2 < τ) (h2 : τ ≤ Real.pi) :
    0 < Real.cos (Real.pi - τ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

private lemma exp_two_riccatiAPos_half_pi {η : ℝ} (hη : η ∈ Set.Ioc (Real.pi / 2) Real.pi) :
    Real.exp (2 * riccatiExponent (riccatiAPos (1 / 2) 0 Real.pi) Real.pi η) =
      (Real.cos (Real.pi - η))⁻¹ := by
  have hθ : ∀ s, thetaPos (1 / 2) 0 Real.pi s = Real.pi - s := fun s ↦ by simp [thetaPos_apply]
  rw [exp_two_mul_riccatiExponent_riccatiAPos (by norm_num) hη.2 fun τ hτ ↦ by
    rw [hθ]; exact cos_pi_sub_pos (lt_of_lt_of_le hη.1 hτ.1) hτ.2]
  rw [hθ, hθ, sub_self, Real.cos_zero, one_div]

private lemma tendsto_inv_cos_pi_sub_atTop :
    Filter.Tendsto (fun η ↦ (Real.cos (Real.pi - η))⁻¹)
      (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2))) Filter.atTop := by
  have hcont : Continuous (fun η : ℝ ↦ Real.cos (Real.pi - η)) :=
    Real.continuous_cos.comp (continuous_const.sub continuous_id)
  have hlim0 : Filter.Tendsto (fun η ↦ Real.cos (Real.pi - η))
      (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2))) (nhds 0) := by
    have h0 : Real.cos (Real.pi - Real.pi / 2) = 0 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simpa only [h0] using (hcont.continuousAt (x := Real.pi / 2)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ η in nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2)),
      0 < Real.cos (Real.pi - η) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi))
      fun η hη ↦ cos_pi_sub_pos hη.1 hη.2.le
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim0, hpos⟩)

/-- Counterexample when an interior Riccati pole lies in `(0, T)`: for `0 < n`, `a = 1 / 2`,
`AT = 0`, `T = Real.pi`, `BT = EuclideanSpace.single ⟨0, hn⟩ 1`, `b = 0`, `lam = 0`, and
`p = TauCeti.heatKernel (1 / 2)`, `Real.pi / 2 ∈ Set.Ioo 0 Real.pi` is a zero of
`Real.cos (thetaPos (1 / 2) 0 Real.pi ·)`, the exponential factor
`Real.exp (2 * riccatiExponent (riccatiAPos (1 / 2) 0 Real.pi) Real.pi η)` diverges to `+∞` as
`η → (Real.pi / 2)⁺`, `riccatiAPos (1 / 2) 0 Real.pi` fails `IntervalIntegrable` on `[0, Real.pi]`
(so `IsBoundedRiccatiCond (riccatiAPos (1 / 2) 0 Real.pi) B Real.pi` fails for every `B`), and both
the variance integrand `Real.exp (4 * riccatiExponent A Real.pi ·)` and the mean integrand
`Real.exp (2 * riccatiExponent A Real.pi ·) • riccatiBPosRepaired (1 / 2) 0 BT Real.pi 0 p 0 ·` fail
`IntervalIntegrable` on `[Real.pi / 2, Real.pi]`. -/
theorem not_isBoundedRiccatiCond_riccatiAPos_interior_pole {n : ℕ} (hn : 0 < n) :
    let A := riccatiAPos (1 / 2) 0 Real.pi
    let BT : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let p : EuclideanSpace ℝ (Fin n) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    let B := riccatiBPosRepaired (1 / 2) 0 BT Real.pi 0 p 0
    Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      Real.cos (thetaPos (1 / 2) 0 Real.pi (Real.pi / 2)) = 0 ∧
      IsJumpDensity p ∧
      Filter.Tendsto (fun η ↦ Real.exp (2 * riccatiExponent A Real.pi η))
        (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2))) Filter.atTop ∧
      ¬ IntervalIntegrable A volume 0 Real.pi ∧
      (∀ B' : ℝ → EuclideanSpace ℝ (Fin n), ¬ IsBoundedRiccatiCond A B' Real.pi) ∧
      ¬ IntervalIntegrable (fun η ↦ Real.exp (4 * riccatiExponent A Real.pi η))
          volume (Real.pi / 2) Real.pi ∧
      ¬ IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A Real.pi η) • B η)
          volume (Real.pi / 2) Real.pi := by
  intro A BT p B
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hpi2_mem : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by positivity, hpi2_lt⟩
  have hθ : ∀ s, thetaPos (1 / 2) 0 Real.pi s = Real.pi - s := fun s ↦ by simp [thetaPos_apply]
  have hcos_zero : Real.cos (thetaPos (1 / 2) 0 Real.pi (Real.pi / 2)) = 0 := by
    rw [hθ, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have htend_exp : Filter.Tendsto (fun η ↦ Real.exp (2 * riccatiExponent A Real.pi η))
      (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2))) Filter.atTop := by
    refine tendsto_inv_cos_pi_sub_atTop.congr' ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hpi2_lt) fun η hη ↦ ?_
    exact (exp_two_riccatiAPos_half_pi ⟨hη.1, hη.2.le⟩).symm
  have hnot_A_half : ¬ IntervalIntegrable A volume (Real.pi / 2) Real.pi := by
    intro hintA
    have hint_on : IntegrableOn A (Set.uIcc (Real.pi / 2) Real.pi) volume := by
      rw [Set.uIcc_of_le hpi2_lt.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpi2_lt.le).mp hintA
    have hprim : ContinuousOn (fun η ↦ ∫ τ in (Real.pi / 2)..η, A τ)
        (Set.Icc (Real.pi / 2) Real.pi) := by
      simpa only [Set.uIcc_of_le hpi2_lt.le] using
        intervalIntegral.continuousOn_primitive_interval hint_on
    have hcont : ContinuousOn
        (fun η ↦ Real.exp (2 * ((∫ τ in (Real.pi / 2)..Real.pi, A τ) -
          ∫ τ in (Real.pi / 2)..η, A τ))) (Set.Icc (Real.pi / 2) Real.pi) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_const.sub hprim))
    have hlim : Filter.Tendsto (fun η ↦ Real.exp (2 * riccatiExponent A Real.pi η))
        (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2)))
        (nhds (Real.exp (2 * ((∫ τ in (Real.pi / 2)..Real.pi, A τ) -
          ∫ τ in (Real.pi / 2)..(Real.pi / 2), A τ)))) := by
      have h1 : Filter.Tendsto
          (fun η ↦ Real.exp (2 * ((∫ τ in (Real.pi / 2)..Real.pi, A τ) -
            ∫ τ in (Real.pi / 2)..η, A τ)))
          (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2)))
          (nhds (Real.exp (2 * ((∫ τ in (Real.pi / 2)..Real.pi, A τ) -
            ∫ τ in (Real.pi / 2)..(Real.pi / 2), A τ)))) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hpi2_lt]
        exact (hcont (Real.pi / 2) ⟨le_rfl, hpi2_lt.le⟩).mono Set.Ioo_subset_Icc_self
      refine h1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hpi2_lt) fun η hη ↦ ?_)
      have hsub : Set.uIcc (Real.pi / 2) η ⊆ Set.uIcc (Real.pi / 2) Real.pi := by
        rw [Set.uIcc_of_le hη.1.le, Set.uIcc_of_le hpi2_lt.le]
        exact Set.Icc_subset_Icc_right hη.2.le
      dsimp only
      rw [riccatiExponent_apply,
        intervalIntegral.integral_interval_sub_left hintA (hintA.mono_set hsub)]
    exact not_tendsto_nhds_of_tendsto_atTop htend_exp _ hlim
  have hnot_A : ¬ IntervalIntegrable A volume 0 Real.pi := fun hint0 ↦ hnot_A_half <| by
    refine hint0.mono_set ?_
    rw [Set.uIcc_of_le hpi2_lt.le, Set.uIcc_of_le Real.pi_pos.le]
    exact Set.Icc_subset_Icc_left hpi2_mem.1.le
  have hnot_exp4 : ¬ IntervalIntegrable (fun η ↦ Real.exp (4 * riccatiExponent A Real.pi η))
      volume (Real.pi / 2) Real.pi := by
    refine not_intervalIntegrable_of_tendsto_integral_right_atTop hpi2_lt ?_
    have htan_tend : Filter.Tendsto (fun η ↦ Real.tan (Real.pi - η))
        (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2))) Filter.atTop := by
      have hsin : Filter.Tendsto (fun η ↦ Real.sin (Real.pi - η))
          (nhdsWithin (Real.pi / 2) (Set.Ioi (Real.pi / 2))) (nhds 1) := by
        have hcont : Continuous (fun η : ℝ ↦ Real.sin (Real.pi - η)) :=
          Real.continuous_sin.comp (continuous_const.sub continuous_id)
        have h1 : Real.sin (Real.pi - Real.pi / 2) = 1 := by
          rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
        simpa only [h1] using (hcont.continuousAt (x := Real.pi / 2)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hprod := tendsto_inv_cos_pi_sub_atTop.atTop_mul_pos zero_lt_one hsin
      refine hprod.congr fun η ↦ ?_
      rw [Real.tan_eq_sin_div_cos, div_eq_inv_mul]
    refine htan_tend.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hpi2_lt) fun η hη ↦ ?_)
    have hcont_f : ContinuousOn (fun s ↦ -Real.tan (Real.pi - s)) (Set.Icc η Real.pi) := by
      refine ContinuousOn.neg ?_
      rw [funext fun s ↦ Real.tan_eq_sin_div_cos (Real.pi - s)]
      exact ContinuousOn.div
        (Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn
        (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn
        fun s hs ↦ (cos_pi_sub_pos (lt_of_lt_of_le hη.1 hs.1) hs.2).ne'
    have hder_f : ∀ s ∈ Set.Ioo η Real.pi,
        HasDerivAt (fun u ↦ -Real.tan (Real.pi - u))
          (Real.exp (4 * riccatiExponent A Real.pi s)) s := fun s hs ↦ by
      have hcos_ne : Real.cos (Real.pi - s) ≠ 0 :=
        (cos_pi_sub_pos (lt_of_lt_of_le hη.1 hs.1.le) hs.2.le).ne'
      have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi - u) (-1) s :=
        (hasDerivAt_id' s).const_sub Real.pi
      have hd := ((Real.hasDerivAt_tan hcos_ne).comp s hlin).neg
      have hexp4 : Real.exp (4 * riccatiExponent A Real.pi s) =
          (Real.cos (Real.pi - s) ^ 2)⁻¹ := by
        have h2 := exp_two_riccatiAPos_half_pi ⟨lt_of_lt_of_le hη.1 hs.1.le, hs.2.le⟩
        have h4 : 4 * riccatiExponent A Real.pi s =
            2 * riccatiExponent A Real.pi s + 2 * riccatiExponent A Real.pi s := by ring
        rw [h4, Real.exp_add, h2, ← sq, inv_pow]
      refine hd.congr_deriv ?_
      rw [hexp4]
      ring
    have hint_g : IntervalIntegrable (fun s ↦ Real.exp (4 * riccatiExponent A Real.pi s))
        volume η Real.pi := by
      have hcg : ContinuousOn (fun s ↦ (Real.cos (Real.pi - s) ^ 2)⁻¹) (Set.Icc η Real.pi) :=
        ContinuousOn.inv₀
          (((Real.continuous_cos.comp (continuous_const.sub continuous_id)).pow 2).continuousOn)
          fun s hs ↦ pow_ne_zero 2 (cos_pi_sub_pos (lt_of_lt_of_le hη.1 hs.1) hs.2).ne'
      refine (hcg.congr fun s hs ↦ ?_).intervalIntegrable_of_Icc hη.2.le
      have h2 := exp_two_riccatiAPos_half_pi ⟨lt_of_lt_of_le hη.1 hs.1, hs.2⟩
      have h4 : 4 * riccatiExponent A Real.pi s =
          2 * riccatiExponent A Real.pi s + 2 * riccatiExponent A Real.pi s := by ring
      rw [h4, Real.exp_add, h2, ← sq, inv_pow]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.2.le hcont_f hder_f hint_g
    dsimp only
    rw [hftc, sub_self, Real.tan_zero, neg_zero, zero_sub, neg_neg]
  have hnot_B : ¬ IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A Real.pi η) • B η)
      volume (Real.pi / 2) Real.pi := by
    intro hintB
    let L := EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)
    have hint_coord : IntervalIntegrable
        (fun η ↦ L (Real.exp (2 * riccatiExponent A Real.pi η) • B η))
        volume (Real.pi / 2) Real.pi := ⟨L.integrable_comp hintB.1, L.integrable_comp hintB.2⟩
    refine hnot_exp4 (hint_coord.congr ?_)
    rw [Set.uIoc_of_le hpi2_lt.le]
    intro η hη
    have hexp2 := exp_two_riccatiAPos_half_pi hη
    have hexp4 : Real.exp (4 * riccatiExponent A Real.pi η) =
        (Real.cos (Real.pi - η))⁻¹ * (Real.cos (Real.pi - η))⁻¹ := by
      have h4 : 4 * riccatiExponent A Real.pi η =
          2 * riccatiExponent A Real.pi η + 2 * riccatiExponent A Real.pi η := by ring
      rw [h4, Real.exp_add, hexp2]
    have hsc : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 2 * (0 : ℝ) ^ 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 / 2 + 2 * (0 : ℝ) ^ 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    change (Real.exp (2 * riccatiExponent A Real.pi η) • B η) ⟨0, hn⟩ =
      Real.exp (4 * riccatiExponent A Real.pi η)
    dsimp only [B, BT]
    rw [riccatiBPosRepaired_apply, hθ, hsc, hexp2, hexp4]
    simp only [zero_smul, neg_zero, smul_zero, add_zero, sub_zero, zero_add,
      smul_smul, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
      ite_true, mul_one]
    ring
  exact ⟨hpi2_mem, hcos_zero, isJumpDensity_heatKernel_half n, htend_exp, hnot_A,
    fun B' hcond ↦ hnot_A (isBoundedRiccatiCond_iff.mp hcond).1, hnot_exp4, hnot_B⟩

end CasePos

end Papers.arxiv_2301_07076

end
