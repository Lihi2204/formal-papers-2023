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

public import PaperLib.Analysis.ODE.DampedOscillation
public import PaperLib.Analysis.ODE.LinearScalar
public import Papers.arxiv_2301_07076.MomentODEs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Linear State-Derivative Feedback Reduction (Corollary 2) and Moment ODE Helpers

Formalization of Section 7, Corollary 2 (`\label{Cor2}`) of Olga S. Rozanova and Mikhail V.
Inyakin, *Properties of moments of density for nonlocal mean field game equations with a quadratic
cost function* (`arXiv:2301.07076`, `main.tex`, lines 331–340),
together with shared calculus and invariant helpers for the constant-coefficient moment ODEs.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Corollary 2 (`\label{Cor2}`, linear state-derivative feedback)**:
  `isMeanBVPSolOn_linearFeedback_iff`, `corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol`,
  `corollary2_overdamped_iff`, `corollary2_critical_iff`, `corollary2_underdamped_iff`,
  `corollary2_degenerate_damped_iff`, `corollary2_degenerate_undamped_iff`,
  `corollary2_classification`.
- **Shared moment-BVP and calculus helpers**:
  `not_isMeanBVPSolOn_of_coord0_secondDeriv_ne`, `varDiv_invariant_eq_const`,
  `hasDerivWithinAt_integral_of_ordConnected`, `isVarBVPClearedSolOn_of_eqOn`.

## Source correspondence

- `main.tex`, Section 7, Corollary 2 (`\label{Cor2}`,
  lines 334–340): `corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol`,
  `corollary2_overdamped_iff`, `corollary2_critical_iff`, `corollary2_underdamped_iff`,
  `corollary2_degenerate_damped_iff`, `corollary2_degenerate_undamped_iff`,
  `corollary2_classification`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open MeasureTheory Set
open scoped InnerProductSpace

section PrivateHelpers

private lemma basis_expand {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

private def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    coordCLM n i v = v i := by
  simp [coordCLM, PiLp.inner_apply, EuclideanSpace.single]


private lemma hasDerivAt_coord_of_hasDerivAt {n : ℕ} {E : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hE : HasDerivAt E v t) (i : Fin n) :
    HasDerivAt (fun s ↦ E s i) (v i) t := by
  have hfn : (fun s ↦ E s i) = fun s ↦ coordCLM n i (E s) :=
    funext fun s ↦ (coordCLM_apply i (E s)).symm
  rw [hfn, ← coordCLM_apply i v]
  exact (coordCLM n i).hasFDerivAt.comp_hasDerivAt t hE

private lemma hasDerivWithinAt_coord_of_hasDerivWithinAt {n : ℕ}
    {E : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {t : ℝ}
    (hE : HasDerivWithinAt E v I t) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ E s i) (v i) I t := by
  have hfn : (fun s ↦ E s i) = fun s ↦ coordCLM n i (E s) :=
    funext fun s ↦ (coordCLM_apply i (E s)).symm
  rw [hfn, ← coordCLM_apply i v]
  exact (coordCLM n i).hasFDerivAt.comp_hasDerivWithinAt t hE

private lemma hasDerivAt_of_coord {n : ℕ} {E E' : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hcoord : ∀ i : Fin n, HasDerivAt (fun s ↦ E s i) (E' t i) t) :
    HasDerivAt E (E' t) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ ↦ (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hE : (fun s ↦ ∑ i : Fin n, E s i • EuclideanSpace.single i (1 : ℝ)) = E :=
    funext fun s ↦ (basis_expand (E s)).symm
  rw [hE, ← basis_expand (E' t)] at hsum
  exact hsum

private lemma secondOrderLinearSol_of_coord_hasDerivAt {n : ℕ} {b₂ α : ℝ}
    {b₀ : EuclideanSpace ℝ (Fin n)} {E E' : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : ∀ t : ℝ, HasDerivAt E (E' t) t ∧
      HasDerivAt E' (-b₂ • E' t - α • E t - b₀) t) (i : Fin n) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α) (fun _ ↦ -b₀ i)
      (fun t ↦ E t i) := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ E s i) (E' t i) t :=
    fun t ↦ hasDerivAt_coord_of_hasDerivAt (h t).1 i
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ E' s i) (-b₂ * E' t i - α * E t i - b₀ i) t :=
    fun t ↦ by
      have hc := hasDerivAt_coord_of_hasDerivAt (h t).2 i
      simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hc
  have hderiv_eq : deriv (fun s ↦ E s i) = fun s ↦ E' s i := funext fun t ↦ (hd1 t).deriv
  have hderiv2_eq : deriv (fun s ↦ E' s i) = fun t ↦ -b₂ * E' t i - α * E t i - b₀ i :=
    funext fun t ↦ (hd2 t).deriv
  have hdiff1 : Differentiable ℝ (fun s ↦ E s i) := fun t ↦ (hd1 t).differentiableAt
  have hdiff2 : Differentiable ℝ (fun s ↦ E' s i) := fun t ↦ (hd2 t).differentiableAt
  refine ⟨?_, fun t ↦ ?_⟩
  · refine (contDiff_nat_iff_iteratedDeriv (n := 2)).mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · interval_cases m
      · simpa using hdiff1.continuous
      · simpa [iteratedDeriv_one, hderiv_eq] using hdiff2.continuous
      · rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, hderiv2_eq]
        exact ((continuous_const.mul hdiff2.continuous).sub
          (continuous_const.mul hdiff1.continuous)).sub continuous_const
    · interval_cases m
      · simpa using hdiff1
      · simpa [iteratedDeriv_one, hderiv_eq] using hdiff2
  · rw [ODE.secondOrderLinearOp_apply, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq,
      hderiv2_eq]
    ring

end PrivateHelpers

/-! ### 1. Corollary 2 (`\label{Cor2}`): Linear state-derivative feedback -/

section Corollary2

/-- On any `I : Set ℝ` satisfying `UniqueDiffOn ℝ I`, `IsMeanBVPSolOn` with constant
`fun _ ↦ a` and linear state-derivative feedback `fun t ↦ b₀ + b₁ • E t + b₂ • derivWithin E I t`
is equivalent to the first-order system `(E, E')` satisfying `HasDerivWithinAt E (E' t) I t` and
`HasDerivWithinAt E' (-b₂ • E' t - (2 * a + b₁) • E t - b₀) I t` on `I`, together with the
boundary conditions `(0 : ℝ) ∈ I → E 0 = E₀` and `T ∈ I → E T = ET`. -/
theorem isMeanBVPSolOn_linearFeedback_iff {n : ℕ} (a b₁ b₂ : ℝ)
    (b₀ E₀ ET : EuclideanSpace ℝ (Fin n)) (T : ℝ) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • derivWithin E I t) E₀ ET T I E ↔
      (∃ E' : ℝ → EuclideanSpace ℝ (Fin n),
        ∀ t ∈ I, HasDerivWithinAt E (E' t) I t ∧
          HasDerivWithinAt E' (-b₂ • E' t - (2 * a + b₁) • E t - b₀) I t) ∧
        ((0 : ℝ) ∈ I → E 0 = E₀) ∧ (T ∈ I → E T = ET) := by
  rw [isMeanBVPSolOn_iff]
  refine and_congr_left' ⟨fun ⟨E', hE'⟩ ↦ ⟨E', fun t ht ↦ ?_⟩, fun ⟨E', hE'⟩ ↦ ⟨E', fun t ht ↦ ?_⟩⟩
  · refine ⟨(hE' t ht).1, (hE' t ht).2.congr_deriv ?_⟩
    rw [(hE' t ht).1.derivWithin (hI t ht)]
    module
  · refine ⟨(hE' t ht).1, (hE' t ht).2.congr_deriv ?_⟩
    rw [(hE' t ht).1.derivWithin (hI t ht)]
    module

/-- Global coordinate reduction for the linear state-derivative feedback mean boundary value
problem: `E` satisfies `IsMeanBVPSolOn` on `Set.univ` with constant `fun _ ↦ a` and feedback
`fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t` iff `E 0 = E₀`, `E T = ET`, and each coordinate
`fun t ↦ E t i` solves
`ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ 2 * a + b₁) (fun _ ↦ -b₀ i)`. -/
theorem corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol {n : ℕ} (a b₁ b₂ : ℝ)
    (b₀ E₀ ET : EuclideanSpace ℝ (Fin n)) (T : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t) E₀ ET T Set.univ E ↔
      E 0 = E₀ ∧ E T = ET ∧
        ∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ 2 * a + b₁)
          (fun _ ↦ -b₀ i) (fun t ↦ E t i) := by
  simp_rw [← derivWithin_univ]
  rw [isMeanBVPSolOn_linearFeedback_iff a b₁ b₂ b₀ E₀ ET T uniqueDiffOn_univ]
  simp only [mem_univ, forall_true_left, hasDerivWithinAt_univ]
  constructor
  · rintro ⟨⟨E', hE'⟩, h0, hT⟩
    exact ⟨h0, hT, secondOrderLinearSol_of_coord_hasDerivAt hE'⟩
  · rintro ⟨h0, hT, hcoord⟩
    let E' : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ WithLp.toLp 2 (fun i ↦ deriv (fun s ↦ E s i) t)
    have hEd : ∀ t : ℝ, HasDerivAt E (E' t) t := fun t ↦
      hasDerivAt_of_coord fun i ↦ ((hcoord i).1.differentiable (by decide) t).hasDerivAt
    refine ⟨⟨E', fun t ↦ ⟨hEd t, hasDerivAt_of_coord (E := E')
      (E' := fun s ↦ -b₂ • E' s - (2 * a + b₁) • E s - b₀) fun i ↦ ?_⟩⟩, h0, hT⟩
    obtain ⟨hC2, heq⟩ := hcoord i
    have hC1_d : ContDiff ℝ 1 (deriv (fun s ↦ E s i)) := (contDiff_succ_iff_deriv.mp hC2).2.2
    have hd2 : HasDerivAt (fun s ↦ E' s i) (iteratedDeriv 2 (fun s ↦ E s i) t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hC1_d.differentiable (by decide)) t).hasDerivAt
    have heq_t := heq t
    simp only [ODE.secondOrderLinearOp_apply, one_mul] at heq_t
    refine hd2.congr_deriv ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change iteratedDeriv 2 (fun s ↦ E s i) t =
      -b₂ * deriv (fun s ↦ E s i) t - (2 * a + b₁) * E t i - b₀ i
    linarith

private lemma isSecondOrderLinearSol_add_part_iff {b₂ α c : ℝ} {y p : ℝ → ℝ}
    (hp : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α) (fun _ ↦ c) p) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α) (fun _ ↦ -c) y ↔
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α) 0 (y + p) := by
  constructor <;> rintro ⟨hC2, heq⟩
  · refine ⟨hC2.add hp.1, fun t ↦ ?_⟩
    rw [ODE.secondOrderLinearOp_add _ _ _ hC2.contDiffAt hp.1.contDiffAt, heq t, hp.2 t]
    simp
  · refine ⟨?_, fun t ↦ ?_⟩
    · convert hC2.sub hp.1 using 1
      ext s; simp
    · have hsub := ODE.secondOrderLinearOp_sub (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α)
        hC2.contDiffAt hp.1.contDiffAt (t := t)
      have hy : (y + p) - p = y := by ext s; simp
      rw [hy] at hsub
      rw [hsub, heq t, hp.2 t]
      simp

private lemma isSecondOrderLinearSol_const_part {b₂ α c : ℝ} (hα : α ≠ 0) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α) (fun _ ↦ c)
      (fun _ ↦ α⁻¹ * c) :=
  ⟨contDiff_const, fun t ↦ by
    simp [ODE.secondOrderLinearOp_apply, iteratedDeriv_const, deriv_const',
      ← mul_assoc, mul_inv_cancel₀ hα]⟩

private lemma isSecondOrderLinearSol_lin_part {b₂ c : ℝ} (hb₂ : b₂ ≠ 0) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ 0) (fun _ ↦ c)
      (fun t ↦ (b₂⁻¹ * t) * c) :=
  ⟨(contDiff_const.mul contDiff_id).mul contDiff_const, fun t ↦ by
    have hd1 : deriv (fun s ↦ (b₂⁻¹ * s) * c) = fun _ ↦ b₂⁻¹ * c := funext fun s ↦ by
      have h := (((hasDerivAt_id' s).const_mul b₂⁻¹).mul_const c).deriv
      simpa only [id_eq, mul_one] using h
    have hd2 : iteratedDeriv 2 (fun s ↦ (b₂⁻¹ * s) * c) t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const']
    simp only [ODE.secondOrderLinearOp_apply, hd1, hd2, mul_zero, zero_mul, add_zero, zero_add]
    rw [← mul_assoc, mul_inv_cancel₀ hb₂, one_mul]⟩

private lemma isSecondOrderLinearSol_quad_part (c : ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ c)
      (fun t ↦ (t ^ 2 / 2) * c) :=
  ⟨((contDiff_id.pow 2).div_const 2).mul contDiff_const, fun t ↦ by
    have hd1 : deriv (fun s ↦ (s ^ 2 / 2) * c) = fun s ↦ s * c := funext fun s ↦ by
      exact ((((hasDerivAt_pow 2 s).div_const 2).mul_const c).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).deriv
    have hd2 : iteratedDeriv 2 (fun s ↦ (s ^ 2 / 2) * c) t = c := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const c).deriv
    simp [ODE.secondOrderLinearOp_apply, hd2]⟩

private lemma forall_coord_exists_pair {n : ℕ} {f₁ f₂ : ℝ → ℝ}
    {E : ℝ → EuclideanSpace ℝ (Fin n)} {q : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin n)} :
    (∀ i : Fin n, ∃ c₁ c₂ : ℝ,
        ∀ t : ℝ, E t i + q t * v i = c₁ * f₁ t + c₂ * f₂ t) ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = f₁ t • C₁ + f₂ t • C₂ - q t • v := by
  constructor
  · intro h
    choose c₁ c₂ hc using h
    refine ⟨WithLp.toLp 2 c₁, WithLp.toLp 2 c₂, fun t ↦ ?_⟩
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hc i t]
  · rintro ⟨C₁, C₂, hE⟩ i
    refine ⟨C₁ i, C₂ i, fun t ↦ ?_⟩
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) (hE t)
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    linarith

private lemma secondOrder_univ_const_rhs_iff {n : ℕ} {b₂ α : ℝ} (hα : α ≠ 0)
    (b₀ : EuclideanSpace ℝ (Fin n)) (E : ℝ → EuclideanSpace ℝ (Fin n)) :
    (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α)
        (fun _ ↦ -b₀ i) (fun t ↦ E t i)) ↔
      ∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ α) 0
        (fun t ↦ E t i + α⁻¹ * b₀ i) :=
  forall_congr' fun _ ↦
    isSecondOrderLinearSol_add_part_iff (isSecondOrderLinearSol_const_part (b₂ := b₂) hα)

/-- Overdamped closed-form characterization for the linear feedback mean ODE on `Set.univ`:
when `2 * a + b₁ ≠ 0` and `0 < ODE.dampedDiscriminant b₂ (2 * a + b₁)`, `E` solves the feedback
mean BVP with boundary values `E 0` and `E T` iff there exist `C₁ C₂ : EuclideanSpace ℝ (Fin n)`
such that for all `t : ℝ`,
`E t = Real.exp (r₁ * t) • C₁ + Real.exp (r₂ * t) • C₂ - (2 * a + b₁)⁻¹ • b₀`, where `r₁` and
`r₂` are `ODE.dampedRoot1 b₂ (2 * a + b₁)` and `ODE.dampedRoot2 b₂ (2 * a + b₁)`. -/
theorem corollary2_overdamped_iff {n : ℕ} {a b₁ b₂ : ℝ} {b₀ : EuclideanSpace ℝ (Fin n)}
    (T : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin n)) (hα : 2 * a + b₁ ≠ 0)
    (hΔ : 0 < ODE.dampedDiscriminant b₂ (2 * a + b₁)) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t)
        (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = Real.exp (ODE.dampedRoot1 b₂ (2 * a + b₁) * t) • C₁ +
          Real.exp (ODE.dampedRoot2 b₂ (2 * a + b₁) * t) • C₂ - (2 * a + b₁)⁻¹ • b₀ := by
  rw [corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol, secondOrder_univ_const_rhs_iff hα]
  simp only [true_and]
  have hlt : 4 * (2 * a + b₁) < b₂ ^ 2 := (ODE.dampedDiscriminant_pos_iff b₂ (2 * a + b₁)).mp hΔ
  have hne : ODE.dampedRoot1 b₂ (2 * a + b₁) ≠ ODE.dampedRoot2 b₂ (2 * a + b₁) :=
    (ODE.dampedRoot2_lt_dampedRoot1_of_gt hlt).ne'
  have hb : (fun _ : ℝ ↦ b₂) =
      fun _ ↦ -(ODE.dampedRoot1 b₂ (2 * a + b₁) + ODE.dampedRoot2 b₂ (2 * a + b₁)) := by
    ext; rw [ODE.dampedRoot1_add_dampedRoot2, neg_neg]
  have hc : (fun _ : ℝ ↦ 2 * a + b₁) =
      fun _ ↦ ODE.dampedRoot1 b₂ (2 * a + b₁) * ODE.dampedRoot2 b₂ (2 * a + b₁) := by
    ext; rw [ODE.dampedRoot1_mul_dampedRoot2 hlt.le]
  rw [hb, hc]
  have heq : (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1)
      (fun _ ↦ -(ODE.dampedRoot1 b₂ (2 * a + b₁) + ODE.dampedRoot2 b₂ (2 * a + b₁)))
      (fun _ ↦ ODE.dampedRoot1 b₂ (2 * a + b₁) * ODE.dampedRoot2 b₂ (2 * a + b₁)) 0
      (fun t ↦ E t i + (2 * a + b₁)⁻¹ * b₀ i)) ↔
      ∀ i : Fin n, ∃ c₁ c₂ : ℝ, ∀ t : ℝ, E t i + (2 * a + b₁)⁻¹ * b₀ i =
        c₁ * Real.exp (ODE.dampedRoot1 b₂ (2 * a + b₁) * t) +
          c₂ * Real.exp (ODE.dampedRoot2 b₂ (2 * a + b₁) * t) :=
    forall_congr' fun i ↦ ODE.isSecondOrderLinearSol_const_distinctRoots_iff hne _
  rw [heq]
  simpa using (forall_coord_exists_pair (q := fun _ ↦ (2 * a + b₁)⁻¹) (v := b₀) (E := E)
    (f₁ := fun t ↦ Real.exp (ODE.dampedRoot1 b₂ (2 * a + b₁) * t))
    (f₂ := fun t ↦ Real.exp (ODE.dampedRoot2 b₂ (2 * a + b₁) * t)))

/-- Critically damped closed-form characterization for the feedback mean ODE on `Set.univ`: when
`2 * a + b₁ ≠ 0` and `ODE.dampedDiscriminant b₂ (2 * a + b₁) = 0`, `E` solves the feedback mean
BVP with boundary values `E 0` and `E T` iff there exist `C₁ C₂ : EuclideanSpace ℝ (Fin n)`
such that for all `t : ℝ`,
`E t = Real.exp ((-b₂ / 2) * t) • (C₁ + t • C₂) - (2 * a + b₁)⁻¹ • b₀`. -/
theorem corollary2_critical_iff {n : ℕ} {a b₁ b₂ : ℝ} {b₀ : EuclideanSpace ℝ (Fin n)}
    (T : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin n)) (hα : 2 * a + b₁ ≠ 0)
    (hΔ : ODE.dampedDiscriminant b₂ (2 * a + b₁) = 0) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t)
        (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = Real.exp ((-b₂ / 2) * t) • (C₁ + t • C₂) - (2 * a + b₁)⁻¹ • b₀ := by
  rw [corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol, secondOrder_univ_const_rhs_iff hα]
  simp only [true_and]
  have hb : (fun _ : ℝ ↦ b₂) = fun _ ↦ -(2 * (-b₂ / 2)) := by ext; ring
  have hc : (fun _ : ℝ ↦ 2 * a + b₁) = fun _ ↦ (-b₂ / 2) ^ 2 := by
    ext; rw [ODE.dampedDiscriminant_apply] at hΔ; linarith
  rw [hb, hc]
  have heq : (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * (-b₂ / 2)))
      (fun _ ↦ (-b₂ / 2) ^ 2) 0 (fun t ↦ E t i + (2 * a + b₁)⁻¹ * b₀ i)) ↔
      ∀ i : Fin n, ∃ c₁ c₂ : ℝ, ∀ t : ℝ, E t i + (2 * a + b₁)⁻¹ * b₀ i =
        c₁ * Real.exp ((-b₂ / 2) * t) + c₂ * (t * Real.exp ((-b₂ / 2) * t)) := by
    refine forall_congr' fun i ↦ (ODE.isSecondOrderLinearSol_const_doubleRoot_iff (-b₂ / 2) _).trans
      (exists₂_congr fun c₁ c₂ ↦ forall_congr' fun t ↦ ?_)
    constructor <;> intro h <;> linarith
  rw [heq]
  have hp := (forall_coord_exists_pair (q := fun _ ↦ (2 * a + b₁)⁻¹) (v := b₀) (E := E)
    (f₁ := fun t ↦ Real.exp ((-b₂ / 2) * t))
    (f₂ := fun t ↦ t * Real.exp ((-b₂ / 2) * t)))
  rw [hp]
  refine exists₂_congr fun C₁ C₂ ↦ forall_congr' fun t ↦ ?_
  simp [smul_add, smul_smul, mul_comm t]

/-- Underdamped closed-form characterization for the linear feedback mean ODE on `Set.univ`:
when `ODE.dampedDiscriminant b₂ (2 * a + b₁) < 0`, `E` solves the feedback mean BVP with boundary
values `E 0` and `E T` iff there exist `C₁ C₂ : EuclideanSpace ℝ (Fin n)` such that for all
`t : ℝ`, with `ω = Real.sqrt (4 * (2 * a + b₁) - b₂ ^ 2) / 2`,
`E t = Real.exp ((-b₂ / 2) * t) • (Real.cos (ω * t) • C₁ + Real.sin (ω * t) • C₂) -`
`(2 * a + b₁)⁻¹ • b₀`. -/
theorem corollary2_underdamped_iff {n : ℕ} {a b₁ b₂ : ℝ} {b₀ : EuclideanSpace ℝ (Fin n)}
    (T : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin n))
    (hΔ : ODE.dampedDiscriminant b₂ (2 * a + b₁) < 0) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t)
        (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = Real.exp ((-b₂ / 2) * t) •
            (Real.cos (Real.sqrt (4 * (2 * a + b₁) - b₂ ^ 2) / 2 * t) • C₁ +
              Real.sin (Real.sqrt (4 * (2 * a + b₁) - b₂ ^ 2) / 2 * t) • C₂) -
          (2 * a + b₁)⁻¹ • b₀ := by
  have hlt : b₂ ^ 2 < 4 * (2 * a + b₁) := (ODE.dampedDiscriminant_neg_iff b₂ (2 * a + b₁)).mp hΔ
  have hα : 2 * a + b₁ ≠ 0 := by nlinarith [sq_nonneg b₂]
  rw [corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol, secondOrder_univ_const_rhs_iff hα]
  simp only [true_and]
  set ω := Real.sqrt (4 * (2 * a + b₁) - b₂ ^ 2) / 2
  have hω : ω ≠ 0 := (div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) two_pos).ne'
  have hb : (fun _ : ℝ ↦ b₂) = fun _ ↦ -(2 * (-b₂ / 2)) := by ext; ring
  have hc : (fun _ : ℝ ↦ 2 * a + b₁) = fun _ ↦ (-b₂ / 2) ^ 2 + ω ^ 2 := by
    ext; dsimp only [ω]; simp_rw [div_pow]; rw [Real.sq_sqrt (sub_pos.mpr hlt).le]; ring
  rw [hb, hc]
  have heq : (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * (-b₂ / 2)))
      (fun _ ↦ (-b₂ / 2) ^ 2 + ω ^ 2) 0 (fun t ↦ E t i + (2 * a + b₁)⁻¹ * b₀ i)) ↔
      ∀ i : Fin n, ∃ c₁ c₂ : ℝ, ∀ t : ℝ, E t i + (2 * a + b₁)⁻¹ * b₀ i =
        c₁ * (Real.exp ((-b₂ / 2) * t) * Real.cos (ω * t)) +
          c₂ * (Real.exp ((-b₂ / 2) * t) * Real.sin (ω * t)) := by
    refine forall_congr' fun i ↦
      (ODE.isSecondOrderLinearSol_const_complexRoots_iff (-b₂ / 2) hω _).trans
        (exists₂_congr fun c₁ c₂ ↦ forall_congr' fun t ↦ ?_)
    constructor <;> intro h <;> linarith
  rw [heq]
  have hp := (forall_coord_exists_pair (q := fun _ ↦ (2 * a + b₁)⁻¹) (v := b₀) (E := E)
    (f₁ := fun t ↦ Real.exp ((-b₂ / 2) * t) * Real.cos (ω * t))
    (f₂ := fun t ↦ Real.exp ((-b₂ / 2) * t) * Real.sin (ω * t)))
  rw [hp]
  refine exists₂_congr fun C₁ C₂ ↦ forall_congr' fun t ↦ ?_
  simp [smul_add, smul_smul]

/-- Degenerate damped closed-form characterization for the feedback mean ODE on `Set.univ`: when
`2 * a + b₁ = 0` and `b₂ ≠ 0`, `E` solves the feedback mean BVP with boundary values `E 0` and
`E T` iff there exist `C₁ C₂ : EuclideanSpace ℝ (Fin n)` such that for all `t : ℝ`,
`E t = C₁ + Real.exp (-b₂ * t) • C₂ - (b₂⁻¹ * t) • b₀`. -/
theorem corollary2_degenerate_damped_iff {n : ℕ} {a b₁ b₂ : ℝ} {b₀ : EuclideanSpace ℝ (Fin n)}
    (T : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin n)) (hα : 2 * a + b₁ = 0) (hb₂ : b₂ ≠ 0) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t)
        (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = C₁ + Real.exp (-b₂ * t) • C₂ - (b₂⁻¹ * t) • b₀ := by
  rw [corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol, hα]
  simp only [true_and]
  have hsub : (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ 0)
      (fun _ ↦ -b₀ i) (fun t ↦ E t i)) ↔
      ∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ 0) 0
        (fun t ↦ E t i + (b₂⁻¹ * t) * b₀ i) :=
    forall_congr' fun i ↦ isSecondOrderLinearSol_add_part_iff (isSecondOrderLinearSol_lin_part hb₂)
  rw [hsub]
  have h_op : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ b₂) (fun _ ↦ 0) 0 =
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -((0 : ℝ) + (-b₂)))
        (fun _ ↦ (0 : ℝ) * (-b₂)) 0 := by
    congr 1 <;> ext <;> ring
  rw [h_op]
  have heq : (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -((0 : ℝ) + (-b₂)))
      (fun _ ↦ (0 : ℝ) * (-b₂)) 0 (fun t ↦ E t i + (b₂⁻¹ * t) * b₀ i)) ↔
      ∀ i : Fin n, ∃ c₁ c₂ : ℝ, ∀ t : ℝ, E t i + (b₂⁻¹ * t) * b₀ i =
        c₁ * (1 : ℝ) + c₂ * Real.exp (-b₂ * t) := by
    refine forall_congr' fun i ↦
      (ODE.isSecondOrderLinearSol_const_distinctRoots_iff (neg_ne_zero.mpr hb₂).symm _).trans ?_
    simp [zero_mul, Real.exp_zero]
  rw [heq]
  simpa using (forall_coord_exists_pair (q := fun t ↦ b₂⁻¹ * t) (v := b₀) (E := E)
    (f₁ := fun _ ↦ (1 : ℝ)) (f₂ := fun t ↦ Real.exp (-b₂ * t)))

/-- Doubly degenerate closed-form characterization for the feedback mean ODE on `Set.univ`: when
`2 * a + b₁ = 0` and `b₂ = 0`, `E` solves the feedback mean BVP with boundary values `E 0` and
`E T` iff there exist `C₁ C₂ : EuclideanSpace ℝ (Fin n)` such that for all `t : ℝ`,
`E t = C₁ + t • C₂ - (t ^ 2 / 2) • b₀`. -/
theorem corollary2_degenerate_undamped_iff {n : ℕ} {a b₁ b₂ : ℝ} {b₀ : EuclideanSpace ℝ (Fin n)}
    (T : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin n)) (hα : 2 * a + b₁ = 0) (hb₂ : b₂ = 0) :
    IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t)
        (E 0) (E T) T Set.univ E ↔
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = C₁ + t • C₂ - (t ^ 2 / 2) • b₀ := by
  rw [corollary2_isMeanBVPSolOn_iff_secondOrderLinearSol, hα, hb₂]
  simp only [true_and]
  have hsub : (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ -b₀ i) (fun t ↦ E t i)) ↔
      ∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) 0
        (fun t ↦ E t i + (t ^ 2 / 2) * b₀ i) :=
    forall_congr' fun i ↦ isSecondOrderLinearSol_add_part_iff (isSecondOrderLinearSol_quad_part _)
  rw [hsub]
  have h_op : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) 0 =
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * (0 : ℝ))) (fun _ ↦ (0 : ℝ) ^ 2) 0 := by
    congr 1 <;> ext <;> ring
  rw [h_op]
  have heq : (∀ i : Fin n, ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * (0 : ℝ)))
      (fun _ ↦ (0 : ℝ) ^ 2) 0 (fun t ↦ E t i + (t ^ 2 / 2) * b₀ i)) ↔
      ∀ i : Fin n, ∃ c₁ c₂ : ℝ, ∀ t : ℝ, E t i + (t ^ 2 / 2) * b₀ i =
        c₁ * (1 : ℝ) + c₂ * t := by
    refine forall_congr' fun i ↦
      (ODE.isSecondOrderLinearSol_const_doubleRoot_iff 0 _).trans
        (exists₂_congr fun c₁ c₂ ↦ forall_congr' fun t ↦ ?_)
    simp [zero_mul, Real.exp_zero]
  rw [heq]
  simpa using (forall_coord_exists_pair (q := fun t ↦ t ^ 2 / 2) (v := b₀) (E := E)
    (f₁ := fun _ ↦ (1 : ℝ)) (f₂ := fun t ↦ t))

/-- Exhaustive closed-form classification for global solutions of the linear state-derivative
feedback mean BVP `IsMeanBVPSolOn` on `Set.univ` across all five parameter regimes determined by
`2 * a + b₁`, `b₂`, and `ODE.dampedDiscriminant b₂ (2 * a + b₁)`. -/
theorem corollary2_classification {n : ℕ} (a b₁ b₂ : ℝ) (b₀ : EuclideanSpace ℝ (Fin n))
    (T : ℝ) (E : ℝ → EuclideanSpace ℝ (Fin n))
    (hE : IsMeanBVPSolOn (fun _ ↦ a) (fun t ↦ b₀ + b₁ • E t + b₂ • deriv E t)
      (E 0) (E T) T Set.univ E) :
    (2 * a + b₁ ≠ 0 ∧ 0 < ODE.dampedDiscriminant b₂ (2 * a + b₁) ∧
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = Real.exp (ODE.dampedRoot1 b₂ (2 * a + b₁) * t) • C₁ +
          Real.exp (ODE.dampedRoot2 b₂ (2 * a + b₁) * t) • C₂ - (2 * a + b₁)⁻¹ • b₀) ∨
    (2 * a + b₁ ≠ 0 ∧ ODE.dampedDiscriminant b₂ (2 * a + b₁) = 0 ∧
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = Real.exp ((-b₂ / 2) * t) • (C₁ + t • C₂) - (2 * a + b₁)⁻¹ • b₀) ∨
    (2 * a + b₁ ≠ 0 ∧ ODE.dampedDiscriminant b₂ (2 * a + b₁) < 0 ∧
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = Real.exp ((-b₂ / 2) * t) •
            (Real.cos (Real.sqrt (4 * (2 * a + b₁) - b₂ ^ 2) / 2 * t) • C₁ +
              Real.sin (Real.sqrt (4 * (2 * a + b₁) - b₂ ^ 2) / 2 * t) • C₂) -
          (2 * a + b₁)⁻¹ • b₀) ∨
    (2 * a + b₁ = 0 ∧ b₂ ≠ 0 ∧
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = C₁ + Real.exp (-b₂ * t) • C₂ - (b₂⁻¹ * t) • b₀) ∨
    (2 * a + b₁ = 0 ∧ b₂ = 0 ∧
      ∃ C₁ C₂ : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        E t = C₁ + t • C₂ - (t ^ 2 / 2) • b₀) := by
  by_cases hα : 2 * a + b₁ = 0
  · by_cases hb₂ : b₂ = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hα, hb₂,
        (corollary2_degenerate_undamped_iff T E hα hb₂).mp hE⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, hb₂,
        (corollary2_degenerate_damped_iff T E hα hb₂).mp hE⟩)))
  · rcases lt_trichotomy (ODE.dampedDiscriminant b₂ (2 * a + b₁)) 0 with hlt | heq | hgt
    · exact Or.inr (Or.inr (Or.inl ⟨hα, hlt, (corollary2_underdamped_iff T E hlt).mp hE⟩))
    · exact Or.inr (Or.inl ⟨hα, heq, (corollary2_critical_iff T E hα heq).mp hE⟩)
    · exact Or.inl ⟨hα, hgt, (corollary2_overdamped_iff T E hα hgt).mp hE⟩

end Corollary2

/-! ### 2. Shared ODE invariant and integral helpers -/

section SharedHelpers

/-- Refutes `IsMeanBVPSolOn` with constant coefficients `a` and `b` on a `UniqueDiffOn ℝ I` set
`I` when coordinate `0` of `E` has within-`I` derivative `v'` on `I`, `v'` has within-`I`
derivative `v'' t` at `t ∈ I`, and `v'' t + 2 * a * E t ⟨0, hn0⟩ + b ⟨0, hn0⟩ ≠ 0`. -/
theorem not_isMeanBVPSolOn_of_coord0_secondDeriv_ne {n : ℕ} (hn0 : 0 < n) (a : ℝ)
    (b E₀ ET : EuclideanSpace ℝ (Fin n)) (T : ℝ) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (E : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ I) {v' v'' : ℝ → ℝ}
    (h1 : ∀ s ∈ I, HasDerivWithinAt (fun τ ↦ E τ ⟨0, hn0⟩) (v' s) I s)
    (h2 : HasDerivWithinAt v' (v'' t) I t)
    (hne : v'' t + 2 * a * E t ⟨0, hn0⟩ + b ⟨0, hn0⟩ ≠ 0) :
    ¬ IsMeanBVPSolOn (fun _ ↦ a) (fun _ ↦ b) E₀ ET T I E := by
  rintro ⟨⟨E', hE'⟩, _, _⟩
  let i₀ : Fin n := ⟨0, hn0⟩
  have hEq1 : ∀ s ∈ I, HasDerivWithinAt (fun τ ↦ E τ i₀) (E' s i₀) I s := fun s hs ↦
    hasDerivWithinAt_coord_of_hasDerivWithinAt (hE' s hs).1 i₀
  have hEq1' : Set.EqOn v' (fun s ↦ E' s i₀) I := fun s hs ↦
    ((h1 s hs).derivWithin (hI s hs)).symm.trans ((hEq1 s hs).derivWithin (hI s hs))
  have hEq2 : HasDerivWithinAt (fun s ↦ E' s i₀) (-(2 * a) * E t i₀ - b i₀) I t := by
    have h := hasDerivWithinAt_coord_of_hasDerivWithinAt (hE' t ht).2 i₀
    refine h.congr_deriv ?_
    simp [smul_eq_mul]
  have hv'' : -(2 * a) * E t i₀ - b i₀ = v'' t :=
    ((hEq2.congr hEq1' (hEq1' ht)).derivWithin (hI t ht)).symm.trans (h2.derivWithin (hI t ht))
  exact hne (by linarith)

/-- First integral and reduced linear second-order ODE for solutions of `IsVarBVPDivSolOn` with
constant coefficient `a` on a convex set `I` containing `t₀`. -/
theorem varDiv_invariant_eq_const {a K V₀ VT T t₀ : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) {V : ℝ → ℝ}
    (hV : IsVarBVPDivSolOn (fun _ ↦ a) K V₀ VT T I V) :
    ∃ V' V'' : ℝ → ℝ, ∃ c : ℝ,
      (∀ t ∈ I, HasDerivWithinAt V (V' t) I t ∧ HasDerivWithinAt V' (V'' t) I t ∧
        V t ≠ 0 ∧ V' t ^ 2 + 8 * a * V t ^ 2 - K ^ 2 = c * V t ∧
        V'' t + 8 * a * V t = c / 2) := by
  obtain ⟨⟨V', V'', h⟩, _, _⟩ := isVarBVPDivSolOn_iff.mp hV
  let J : ℝ → ℝ := fun s ↦ (V' s ^ 2 + 8 * a * V s ^ 2 - K ^ 2) / V s
  have hJ : ∀ s ∈ I, HasDerivWithinAt J 0 I s := fun s hs ↦ by
    obtain ⟨hd1, hd2, hne, heq⟩ := h s hs
    have hcl : 2 * V s * (V'' s + 4 * a * V s) - V' s ^ 2 + K ^ 2 = 0 := by
      rw [sub_eq_zero, eq_div_iff (mul_ne_zero two_ne_zero hne)] at heq
      linarith
    have hdnum : HasDerivWithinAt (fun τ ↦ V' τ ^ 2 + 8 * a * V τ ^ 2 - K ^ 2)
        (2 * V' s * V'' s + 8 * a * (2 * V s * V' s)) I s := by
      have h1 := (hd2.mul hd2).add ((hd1.mul hd1).const_mul (8 * a))
      exact ((h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp [sq])
        (by simp [sq])).sub_const (K ^ 2)).congr_deriv (by ring)
    refine (hdnum.div hd1 hne).congr_deriv ?_
    field_simp [hne]
    linear_combination V' s * hcl
  refine ⟨V', V'', J t₀, fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2, hne, heq⟩ := h t ht
  have hcl : 2 * V t * (V'' t + 4 * a * V t) - V' t ^ 2 + K ^ 2 = 0 := by
    rw [sub_eq_zero, eq_div_iff (mul_ne_zero two_ne_zero hne)] at heq
    linarith
  have hbd := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hJ (C := 0)
    (fun _ _ ↦ norm_zero.le) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd
  have hinv : V' t ^ 2 + 8 * a * V t ^ 2 - K ^ 2 = J t₀ * V t := by
    have heqt : J t = J t₀ := hbd
    dsimp only [J] at heqt
    exact (div_eq_iff hne).mp heqt
  have h2nd : 2 * V t * (V'' t + 8 * a * V t - J t₀ / 2) = 0 := by
    linear_combination hcl + hinv
  have h2V : 2 * V t ≠ 0 := mul_ne_zero two_ne_zero hne
  exact ⟨hd1, hd2, hne, hinv, by linarith [(mul_eq_zero.mp h2nd).resolve_left h2V]⟩

/-- Fundamental theorem of calculus for `fun u ↦ ∫ s in t₀..u, g s` within an order-connected
set `J : Set ℝ`, when `g` is continuous on `J` and `t₀, t ∈ J`. -/
theorem hasDerivWithinAt_integral_of_ordConnected {J : Set ℝ} (hJc : J.OrdConnected)
    {g : ℝ → ℝ} (hg : ContinuousOn g J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) J t := by
  have hunion : J = (J ∩ Set.Ici t) ∪ (J ∩ Set.Iic t) :=
    Set.ext fun x ↦ ⟨fun hx ↦ (le_total t x).imp (⟨hx, ·⟩) (⟨hx, ·⟩), (·.elim And.left And.left)⟩
  have h_int : IntervalIntegrable g volume t₀ t :=
    (hg.mono (hJc.uIcc_subset ht₀ ht)).intervalIntegrable
  have h_sing : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) {t} t := by
    rw [hasDerivWithinAt_iff_isLittleO]; simp [nhdsWithin_singleton]
  have h_icc {a b : ℝ} (hsub : Set.Icc a b ⊆ J) (hmem : t ∈ Set.Icc a b) :
      HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Set.Icc a b) t :=
    have hftc : Fact (t ∈ Set.Icc a b) := ⟨hmem⟩
    intervalIntegral.integral_hasDerivWithinAt_right h_int
      ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg t ht).mono hsub)
  have h_right : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Set.Ici t) t := by
    by_cases hex : ∃ b ∈ J, t < b
    · obtain ⟨b, hb, htb⟩ := hex
      exact ((h_icc (hJc.out ht hb) ⟨le_rfl, htb.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE htb)).mono Set.inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, htx⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm (hex x hxJ) htx)
  have h_left : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Set.Iic t) t := by
    by_cases hex : ∃ a ∈ J, a < t
    · obtain ⟨a, ha, hat⟩ := hex
      exact ((h_icc (hJc.out ha ht) ⟨hat.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hat)).mono Set.inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, hxt⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm hxt (hex x hxJ))
  exact hunion ▸ h_right.union h_left

/-- Restricts a global solution `W` of `IsVarBVPClearedSolOn` on `Set.univ` with constant
coefficient `a` to any subset `I : Set ℝ` on which `V` agrees pointwise with `W`. -/
theorem isVarBVPClearedSolOn_of_eqOn {a K T : ℝ} {I : Set ℝ} {V W : ℝ → ℝ}
    (hW : IsVarBVPClearedSolOn (fun _ ↦ a) K (W 0) (W T) T Set.univ W)
    (hVeq : ∀ t ∈ I, V t = W t) :
    IsVarBVPClearedSolOn (fun _ ↦ a) K (V 0) (V T) T I V := by
  obtain ⟨⟨W', W'', h⟩, _, _⟩ := isVarBVPClearedSolOn_iff.mp hW
  refine ⟨⟨W', W'', fun t ht ↦ ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨hd1, hd2, heq⟩ := h t (Set.mem_univ t)
  rw [hasDerivWithinAt_univ] at hd1 hd2
  refine ⟨hd1.hasDerivWithinAt.congr (fun s hs ↦ hVeq s hs) (hVeq t ht),
    hd2.hasDerivWithinAt, ?_⟩
  rw [hVeq t ht]
  exact heq

end SharedHelpers

end Papers.arxiv_2301_07076

end
