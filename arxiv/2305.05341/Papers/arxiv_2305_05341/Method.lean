module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bharat Kumar, Deepmala, and A. K. Das, "More on Projected Type Iteration Method and Linear
Complementarity Problem", arXiv:2305.05341 (arXiv:2305.05341v1),
https://arxiv.org/abs/2305.05341. Original paper copyright (c) 2023 Bharat Kumar, Deepmala,
and A. K. Das, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Optimization.Complementarity.Basic
public import Papers.arxiv_2305_05341.Preliminaries

/-!
# Fixed-Point Equivalence, Method 3.1, and Projected Relaxation Schemes

This module formalizes Section 3 of Bharat Kumar, Deepmala, and A. K. Das,
*More on Projected Type Iteration Method and Linear Complementarity Problem*
(`arXiv:2305.05341v1`):

1. **Positive-part projection, Method 3.1 iteration, and Euclidean residual**:
   `posPart`, `posPart_eq_posPart`, `projectedStep`, `methodSeq`, `methodSeq_zero_of_nonneg`,
   `lcpResidual`, zero-residual LCP characterization (`lcpResidual_eq_zero_iff_isLCPSolution`),
   continuity (`continuous_lcpResidual`), and asymptotic stopping-criterion termination
   (`eventually_lcpResidual_lt_of_tendsto`).
2. **Fixed-point equivalence**: `isLCPSolution_iff_uninverted_fixedPoint`,
   `isLCPSolution_iff_eq_projectedStep`, `isLCPSolution_posPart_iff_eq_projectedStep`, and
   `isLCPSolution_iff_exists_posPart_eq_projectedStep`, establishing equivalence between
   `Complementarity.IsLCPSolution A σ λ` and the projected fixed-point equation for
   `A = (M + I + D_A) - (N + I + D_A)`.
3. **Projected relaxation schemes and specialization chain**:
   * NPGS (`npgsM`, `npgsN`, `npgsStep`, `splitting_npgs`, `projectedStep_npgs_eq`),
   * Repaired NPSOR (`npsorM`, `npsorN`, `npsorStep`, `splitting_npsor`, `projectedStep_npsor_eq`),
   * Repaired NPAOR (`npaorM`, `npaorN`, `npaorStep`, `splitting_npaor`, `projectedStep_npaor_eq`),
   * NPJ (`npjM`, `npjN`, `npjStep`, `splitting_npj`, `projectedStep_npj_eq`),
   * Splitting specialization identities (`npaorM_self_eq_npsorM`, `npaorN_self_eq_npsorN`,
     `npaorM_one_one_eq_npgsM`, `npaorN_one_one_eq_npgsN`, `npaorM_one_zero_eq_npjM`,
     `npaorN_one_zero_eq_npjN`) and step specialization identities
     (`npaorStep_self_eq_npsorStep`, `npaorStep_one_one_eq_npgsStep`,
     `npaorStep_one_zero_eq_npjStep`).

## Main declarations

* `Papers.arxiv_2305_05341.posPart`,
  `Papers.arxiv_2305_05341.posPart_eq_posPart`,
  `Papers.arxiv_2305_05341.projectedStep`,
  `Papers.arxiv_2305_05341.methodSeq`,
  `Papers.arxiv_2305_05341.methodSeq_zero_of_nonneg`,
  `Papers.arxiv_2305_05341.lcpResidual`,
  `Papers.arxiv_2305_05341.lcpResidual_eq_zero_iff_isLCPSolution`,
  `Papers.arxiv_2305_05341.continuous_lcpResidual`,
  `Papers.arxiv_2305_05341.eventually_lcpResidual_lt_of_tendsto`.
* `Papers.arxiv_2305_05341.isLCPSolution_iff_uninverted_fixedPoint`,
  `Papers.arxiv_2305_05341.isLCPSolution_iff_eq_projectedStep`,
  `Papers.arxiv_2305_05341.isLCPSolution_posPart_iff_eq_projectedStep`,
  `Papers.arxiv_2305_05341.isLCPSolution_iff_exists_posPart_eq_projectedStep`.
* `Papers.arxiv_2305_05341.npgsM`, `Papers.arxiv_2305_05341.npgsN`,
  `Papers.arxiv_2305_05341.npgsStep`,
  `Papers.arxiv_2305_05341.splitting_npgs`,
  `Papers.arxiv_2305_05341.projectedStep_npgs_eq`.
* `Papers.arxiv_2305_05341.npsorM`, `Papers.arxiv_2305_05341.npsorN`,
  `Papers.arxiv_2305_05341.npsorStep`,
  `Papers.arxiv_2305_05341.splitting_npsor`,
  `Papers.arxiv_2305_05341.projectedStep_npsor_eq`.
* `Papers.arxiv_2305_05341.npaorM`, `Papers.arxiv_2305_05341.npaorN`,
  `Papers.arxiv_2305_05341.npaorStep`,
  `Papers.arxiv_2305_05341.splitting_npaor`,
  `Papers.arxiv_2305_05341.projectedStep_npaor_eq`.
* `Papers.arxiv_2305_05341.npjM`, `Papers.arxiv_2305_05341.npjN`,
  `Papers.arxiv_2305_05341.npjStep`, `Papers.arxiv_2305_05341.splitting_npj`,
  `Papers.arxiv_2305_05341.projectedStep_npj_eq`.
* `Papers.arxiv_2305_05341.npaorM_self_eq_npsorM`,
  `Papers.arxiv_2305_05341.npaorN_self_eq_npsorN`,
  `Papers.arxiv_2305_05341.npaorM_one_one_eq_npgsM`,
  `Papers.arxiv_2305_05341.npaorN_one_one_eq_npgsN`,
  `Papers.arxiv_2305_05341.npaorM_one_zero_eq_npjM`,
  `Papers.arxiv_2305_05341.npaorN_one_zero_eq_npjN`,
  `Papers.arxiv_2305_05341.npaorStep_self_eq_npsorStep`,
  `Papers.arxiv_2305_05341.npaorStep_one_one_eq_npgsStep`,
  `Papers.arxiv_2305_05341.npaorStep_one_zero_eq_npjStep`.

## Source correspondence

Corresponds to Section 3 (`\label{thm1}`, lines 133–194) of
`main.tex` (`arXiv:2305.05341v1`):
* Lines 134–152 (`\label{thm1}`, `\eqref{eq2}`, `\eqref{eq2'}`): `posPart`, `posPart_eq_posPart`,
  `projectedStep`, `isLCPSolution_iff_uninverted_fixedPoint`,
  `isLCPSolution_iff_eq_projectedStep`, `isLCPSolution_posPart_iff_eq_projectedStep`,
  `isLCPSolution_iff_exists_posPart_eq_projectedStep`.
* Lines 155–170 (`\label{mthd1}`, `\eqref{eq003}`, Step 1–3, `Res(λ^{(η)})`): `methodSeq`,
  `methodSeq_zero_of_nonneg`, `lcpResidual`, `lcpResidual_eq_zero_iff_isLCPSolution`,
  `continuous_lcpResidual`, `eventually_lcpResidual_lt_of_tendsto`.
* Lines 172–178 (Item 1, NPGS): `npgsM`, `npgsN`, `npgsStep`, `splitting_npgs`,
  `projectedStep_npgs_eq`.
* Lines 179–184 (Item 2, repaired NPSOR): `npsorM`, `npsorN`, `npsorStep`, `splitting_npsor`,
  `projectedStep_npsor_eq`.
* Lines 185–190 (Item 3, repaired NPAOR): `npaorM`, `npaorN`, `npaorStep`, `splitting_npaor`,
  `projectedStep_npaor_eq`.
* Line 193 (NPAOR specialization to NPSOR, NPGS, NPJ): `npjM`, `npjN`, `npjStep`, `splitting_npj`,
  `projectedStep_npj_eq`, `npaorM_self_eq_npsorM`, `npaorN_self_eq_npsorN`,
  `npaorM_one_one_eq_npgsM`, `npaorN_one_one_eq_npgsN`, `npaorM_one_zero_eq_npjM`,
  `npaorN_one_zero_eq_npjN`, `npaorStep_self_eq_npsorStep`, `npaorStep_one_one_eq_npgsStep`,
  `npaorStep_one_zero_eq_npjStep`.

## Formalization Notes

* Section 3 Item 2 (lines 182–183) omits the factor `α₁` before `U_A` and `D_A` in the displayed
  NPSOR update; `npsorStep` and `projectedStep_npsor_eq` formalize the repaired formula matching
  the stated splitting `(α₁⁻¹ D_A - L_A, (α₁⁻¹ - 1) D_A + U_A)`.
* Section 3 Item 3 (lines 188–189) writes `(α₁ - β₁) U_A + α₁ I + D_A` in place of
  `(α₁ - β₁) L_A + α₁ U_A + α₁ I + α₁ D_A` in the displayed NPAOR update; `npaorStep`,
  `projectedStep_npaor_eq`, and the specialization chain formalize the repaired formula.
  Compiling counterexamples to the printed equations appear in
  `Papers/arxiv_2305_05341/Errata.lean`.
-/

public section

namespace Papers.arxiv_2305_05341

open Filter Matrix Complementarity
open scoped Topology

/-! ### 1. Positive-part projection, Method 3.1 step, and Euclidean LCP residual -/

section PosPart

/-- Coordinatewise positive-part projection `ζ₊ := max(0, ζ)`. -/
def posPart {ι : Type*} (ζ : ι → ℝ) : ι → ℝ :=
  fun i ↦ max (ζ i) 0

/-- Definitional expansion of `posPart`. -/
theorem posPart_def {ι : Type*} (ζ : ι → ℝ) : posPart ζ = fun i ↦ max (ζ i) 0 := by
  rfl

/-- Coordinatewise evaluation of `posPart`. -/
@[simp, grind =]
theorem posPart_apply {ι : Type*} (ζ : ι → ℝ) (i : ι) : posPart ζ i = max (ζ i) 0 := by
  rfl

/-- Every coordinate of `posPart ζ` is nonnegative. -/
theorem posPart_nonneg {ι : Type*} (ζ : ι → ℝ) (i : ι) : 0 ≤ posPart ζ i :=
  le_max_right (ζ i) 0

/-- If `x ≥ 0` coordinatewise, then `posPart x = x`. -/
theorem posPart_eq_self_of_nonneg {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    posPart x = x := by
  ext i
  exact max_eq_left (hx i)

/-- `posPart` is idempotent. -/
@[simp, grind =]
theorem posPart_posPart {ι : Type*} (ζ : ι → ℝ) : posPart (posPart ζ) = posPart ζ :=
  posPart_eq_self_of_nonneg (posPart_nonneg ζ)

/-- `posPart` agrees with Mathlib's coordinatewise positive part `ζ⁺`. -/
theorem posPart_eq_posPart {ι : Type*} (ζ : ι → ℝ) : posPart ζ = ζ⁺ := by
  rfl

end PosPart

section MethodDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One step of the fixed-point map `(M + 2I + D_A)⁻¹ ((N + I + D_A) x + |(A - I) x + σ| - σ)`.
-/
noncomputable def projectedStep (M N A : Matrix ι ι ℝ) (σ x : ι → ℝ) : ι → ℝ :=
  (M + (2 : ℝ) • 1 + A.diagPart)⁻¹ *ᵥ
    ((N + 1 + A.diagPart) *ᵥ x + |((A - 1) *ᵥ x + σ)| - σ)

/-- Definitional expansion of `projectedStep`. -/
theorem projectedStep_def (M N A : Matrix ι ι ℝ) (σ x : ι → ℝ) :
    projectedStep M N A σ x =
      (M + (2 : ℝ) • 1 + A.diagPart)⁻¹ *ᵥ
        ((N + 1 + A.diagPart) *ᵥ x + |((A - 1) *ᵥ x + σ)| - σ) := by
  rfl

/-- Coordinatewise evaluation of `projectedStep`. -/
@[simp, grind =]
theorem projectedStep_apply (M N A : Matrix ι ι ℝ) (σ x : ι → ℝ) (i : ι) :
    projectedStep M N A σ x i =
      ((M + (2 : ℝ) • 1 + A.diagPart)⁻¹ *ᵥ
        ((N + 1 + A.diagPart) *ᵥ x + |((A - 1) *ᵥ x + σ)| - σ)) i := by
  rfl

/-- The sequence `{ζ₊^{(η)}}_{η ≥ 0}` generated by iterating `projectedStep M N A σ` starting from
`ζ₊^{(0)} = posPart ζ₀`. -/
noncomputable def methodSeq (M N A : Matrix ι ι ℝ) (σ ζ₀ : ι → ℝ) : ℕ → ι → ℝ :=
  fun η ↦ (projectedStep M N A σ)^[η] (posPart ζ₀)

/-- Definitional expansion of `methodSeq`. -/
theorem methodSeq_def (M N A : Matrix ι ι ℝ) (σ ζ₀ : ι → ℝ) (η : ℕ) :
    methodSeq M N A σ ζ₀ η = (projectedStep M N A σ)^[η] (posPart ζ₀) := by
  rfl

/-- Initial term of `methodSeq` at `η = 0`. -/
@[simp, grind =]
theorem methodSeq_zero (M N A : Matrix ι ι ℝ) (σ ζ₀ : ι → ℝ) :
    methodSeq M N A σ ζ₀ 0 = posPart ζ₀ := by
  rfl

/-- Recurrence relation for `methodSeq` at `η + 1`. -/
@[simp, grind =]
theorem methodSeq_succ (M N A : Matrix ι ι ℝ) (σ ζ₀ : ι → ℝ) (η : ℕ) :
    methodSeq M N A σ ζ₀ (η + 1) = projectedStep M N A σ (methodSeq M N A σ ζ₀ η) :=
  Function.iterate_succ_apply' (projectedStep M N A σ) η (posPart ζ₀)

/-- For a nonnegative initial vector `lam₀ ≥ 0`, `methodSeq M N A σ lam₀ 0 = lam₀`. -/
theorem methodSeq_zero_of_nonneg (M N A : Matrix ι ι ℝ) (σ : ι → ℝ) {lam₀ : ι → ℝ}
    (h₀ : ∀ i, 0 ≤ lam₀ i) : methodSeq M N A σ lam₀ 0 = lam₀ := by
  rw [methodSeq_zero, posPart_eq_self_of_nonneg h₀]

end MethodDefs

section Residual

variable {ι : Type*} [Fintype ι]

/-- Euclidean LCP residual `Res(lam) := ‖min(lam, A *ᵥ lam + σ)‖₂` on `EuclideanSpace ℝ ι`. -/
noncomputable def lcpResidual (A : Matrix ι ι ℝ) (σ lam : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fun i ↦ min (lam i) ((A *ᵥ lam + σ) i))‖

/-- Definitional expansion of `lcpResidual`. -/
theorem lcpResidual_def (A : Matrix ι ι ℝ) (σ lam : ι → ℝ) :
    lcpResidual A σ lam = ‖WithLp.toLp 2 (fun i ↦ min (lam i) ((A *ᵥ lam + σ) i))‖ := by
  rfl

/-- The LCP residual is always nonnegative. -/
theorem lcpResidual_nonneg (A : Matrix ι ι ℝ) (σ lam : ι → ℝ) : 0 ≤ lcpResidual A σ lam :=
  norm_nonneg _

/-- `lcpResidual A σ lam = 0` if and only if `lam` solves `LCP(σ, A)`. -/
theorem lcpResidual_eq_zero_iff_isLCPSolution (A : Matrix ι ι ℝ) (σ lam : ι → ℝ) :
    lcpResidual A σ lam = 0 ↔ IsLCPSolution A σ lam := by
  rw [lcpResidual_def, norm_eq_zero, isLCPSolution_iff]
  have hmin_iff : ∀ a b : ℝ, min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := fun a b ↦ by
    constructor
    · intro h0
      have ha : 0 ≤ a := h0 ▸ min_le_left a b
      have hb : 0 ≤ b := h0 ▸ min_le_right a b
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab] at h0; exact ⟨ha, hb, by simp [h0]⟩
      · rw [min_eq_right hba] at h0; exact ⟨ha, hb, by simp [h0]⟩
    · rintro ⟨ha, hb, hab⟩
      rcases mul_eq_zero.mp hab with rfl | rfl
      · exact min_eq_left hb
      · exact min_eq_right ha
  constructor
  · intro h0
    have hcoord : ∀ i, min (lam i) ((A *ᵥ lam + σ) i) = 0 := fun i ↦ by
      have hi := congrArg (fun w : EuclideanSpace ℝ ι ↦ w i) h0
      simpa using hi
    refine ⟨fun i ↦ ((hmin_iff _ _).mp (hcoord i)).1,
      fun i ↦ ((hmin_iff _ _).mp (hcoord i)).2.1,
      fun i ↦ ((hmin_iff _ _).mp (hcoord i)).2.2⟩
  · rintro ⟨h1, h2, h3⟩
    ext i
    exact (hmin_iff _ _).mpr ⟨h1 i, h2 i, h3 i⟩

/-- The Euclidean residual `lam ↦ lcpResidual A σ lam` is continuous on `ι → ℝ`. -/
theorem continuous_lcpResidual (A : Matrix ι ι ℝ) (σ : ι → ℝ) :
    Continuous (lcpResidual A σ) := by
  have hvec : Continuous (fun lam : ι → ℝ ↦ fun i ↦ min (lam i) ((A *ᵥ lam + σ) i)) := by
    refine continuous_pi fun i ↦ ?_
    exact (continuous_apply i).min
      ((continuous_apply i).comp
        (A.mulVecLin.toContinuousLinearMap.continuous.add continuous_const))
  have hlp :
      Continuous (fun lam : ι → ℝ ↦ WithLp.toLp 2 (fun i ↦ min (lam i) ((A *ᵥ lam + σ) i))) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.comp hvec
  exact hlp.norm

/-- Stopping criterion: whenever a sequence converges to a solution `ζStar` of `LCP(σ, A)`, the
residual `lcpResidual A σ (seq η)` is eventually strictly below any `ε > 0`. -/
theorem eventually_lcpResidual_lt_of_tendsto {A : Matrix ι ι ℝ} {σ ζStar : ι → ℝ}
    (hsol : IsLCPSolution A σ ζStar) {seq : ℕ → ι → ℝ} (hlim : Tendsto seq atTop (𝓝 ζStar))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in atTop, lcpResidual A σ (seq η) < ε := by
  have hres0 : lcpResidual A σ ζStar = 0 :=
    (lcpResidual_eq_zero_iff_isLCPSolution A σ ζStar).mpr hsol
  have hres_lim : Tendsto (fun η ↦ lcpResidual A σ (seq η)) atTop (𝓝 0) :=
    hres0 ▸ (continuous_lcpResidual A σ).continuousAt.tendsto.comp hlim
  exact hres_lim.eventually (gt_mem_nhds hε)

end Residual

/-! ### 2. Fixed-point equivalence for `LCP(σ, A)` -/

section FixedPointEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uninverted fixed-point equivalence: for any splitting `A = (M + I + D_A) - (N + I + D_A)`,
`lam` solves `LCP(σ, A)` if and only if
`(M + 2I + D_A) lam = (N + I + D_A) lam + |(A - I) lam + σ| - σ`. -/
theorem isLCPSolution_iff_uninverted_fixedPoint {A M N : Matrix ι ι ℝ}
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart)) (σ lam : ι → ℝ) :
    IsLCPSolution A σ lam ↔
      (M + (2 : ℝ) • 1 + A.diagPart) *ᵥ lam =
        (N + 1 + A.diagPart) *ᵥ lam + |((A - 1) *ᵥ lam + σ)| - σ := by
  rw [isLCPSolution_iff_dotProduct_eq_zero,
    nonneg_and_dotProduct_eq_zero_iff_add_eq_abs_sub]
  have hadd_eq : (M + (2 : ℝ) • 1 + A.diagPart) - (N + 1 + A.diagPart) = 1 + A := by
    rw [hsplit]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  constructor
  · intro heq
    have hcoord : ∀ i, lam i + (A *ᵥ lam + σ) i = |(A *ᵥ lam + σ) i - lam i| := fun i ↦ by
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.abs_apply, Pi.sub_apply] at hi
      rwa [abs_sub_comm] at hi
    have hlin : (1 + A) *ᵥ lam = |((A - 1) *ᵥ lam + σ)| - σ := by
      ext i
      have hi := hcoord i
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Pi.add_apply,
        Pi.sub_apply, Pi.abs_apply] at hi ⊢
      rw [show (A *ᵥ lam) i - lam i + σ i = (A *ᵥ lam) i + σ i - lam i by ring]
      linarith
    rw [← hadd_eq, Matrix.sub_mulVec] at hlin
    ext i
    have hi := congrFun hlin i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  · intro heq
    have hlin : (1 + A) *ᵥ lam = |((A - 1) *ᵥ lam + σ)| - σ := by
      rw [← hadd_eq, Matrix.sub_mulVec]
      ext i
      have hi := congrFun heq i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
      linarith
    ext i
    have hi := congrFun hlin i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Pi.add_apply,
      Pi.sub_apply, Pi.abs_apply] at hi ⊢
    rw [abs_sub_comm, show (A *ᵥ lam) i + σ i - lam i = (A *ᵥ lam) i - lam i + σ i by ring]
    linarith

/-- Fixed-point equivalence for `LCP(σ, A)`: when `A = (M + I + D_A) - (N + I + D_A)` and
`M + 2I + D_A` is nonsingular, `lam` solves `LCP(σ, A)` iff `lam = projectedStep M N A σ lam`. -/
theorem isLCPSolution_iff_eq_projectedStep {A M N : Matrix ι ι ℝ}
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart))
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart)) (σ lam : ι → ℝ) :
    IsLCPSolution A σ lam ↔ lam = projectedStep M N A σ lam := by
  rw [isLCPSolution_iff_uninverted_fixedPoint hsplit σ lam]
  have hdet : IsUnit (M + (2 : ℝ) • 1 + A.diagPart).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  constructor
  · intro hmul
    rw [projectedStep_def, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro hfix
    conv_lhs => rw [hfix]
    rw [projectedStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]

/-- Projected-variable fixed-point equivalence with `λ = posPart ζ`:
`IsLCPSolution A σ (posPart ζ) ↔ posPart ζ = projectedStep M N A σ (posPart ζ)`. -/
theorem isLCPSolution_posPart_iff_eq_projectedStep {A M N : Matrix ι ι ℝ}
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart))
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart)) (σ ζ : ι → ℝ) :
    IsLCPSolution A σ (posPart ζ) ↔ posPart ζ = projectedStep M N A σ (posPart ζ) :=
  isLCPSolution_iff_eq_projectedStep hsplit hunit σ (posPart ζ)

/-- Existential projected-variable fixed-point equivalence (Theorem 3.1): `IsLCPSolution A σ lam`
holds iff there exists `ζ` with `lam = posPart ζ` and
`posPart ζ = projectedStep M N A σ (posPart ζ)`. -/
theorem isLCPSolution_iff_exists_posPart_eq_projectedStep {A M N : Matrix ι ι ℝ}
    (hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart))
    (hunit : IsUnit (M + (2 : ℝ) • 1 + A.diagPart)) (σ lam : ι → ℝ) :
    IsLCPSolution A σ lam ↔
      ∃ ζ : ι → ℝ, lam = posPart ζ ∧ posPart ζ = projectedStep M N A σ (posPart ζ) := by
  constructor
  · intro hsol
    have hnn : ∀ i, 0 ≤ lam i := (isLCPSolution_iff.mp hsol).1
    have hself : posPart lam = lam := posPart_eq_self_of_nonneg hnn
    refine ⟨lam, hself.symm, ?_⟩
    rw [hself]
    exact (isLCPSolution_iff_eq_projectedStep hsplit hunit σ lam).mp hsol
  · rintro ⟨ζ, rfl, hfix⟩
    exact (isLCPSolution_posPart_iff_eq_projectedStep hsplit hunit σ ζ).mpr hfix

end FixedPointEquivalence

/-! ### 3. Projected Gauss–Seidel, SOR, AOR, and Jacobi specializations -/

section RelaxationSplittings

variable {ι : Type*} [LinearOrder ι]

/-- Splitting left matrix for the NPGS method: `D_A - L_A`. -/
def npgsM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A.diagPart - A.strictLowerNegPart

/-- Definitional expansion of `npgsM`. -/
theorem npgsM_def (A : Matrix ι ι ℝ) : npgsM A = A.diagPart - A.strictLowerNegPart := by
  rfl

/-- Splitting right matrix for the NPGS method: `U_A`. -/
def npgsN (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A.strictUpperNegPart

/-- Definitional expansion of `npgsN`. -/
theorem npgsN_def (A : Matrix ι ι ℝ) : npgsN A = A.strictUpperNegPart := by
  rfl

/-- Splitting identity for NPGS: `A = (npgsM A + I + D_A) - (npgsN A + I + D_A)`. -/
theorem splitting_npgs (A : Matrix ι ι ℝ) :
    A = (npgsM A + 1 + A.diagPart) - (npgsN A + 1 + A.diagPart) := by
  have hdec := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
  rw [npgsM_def, npgsN_def]
  ext i j
  have hij := congr_fun₂ hdec i j
  simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
  linarith

/-- Splitting left matrix for the NPSOR method: `α₁⁻¹ D_A - L_A`. -/
noncomputable def npsorM (A : Matrix ι ι ℝ) (α₁ : ℝ) : Matrix ι ι ℝ :=
  A.sorM α₁

/-- Definitional expansion of `npsorM`. -/
theorem npsorM_def (A : Matrix ι ι ℝ) (α₁ : ℝ) : npsorM A α₁ = A.sorM α₁ := by
  rfl

/-- Splitting right matrix for the NPSOR method: `(α₁⁻¹ - 1) D_A + U_A`. -/
noncomputable def npsorN (A : Matrix ι ι ℝ) (α₁ : ℝ) : Matrix ι ι ℝ :=
  A.sorN α₁

/-- Definitional expansion of `npsorN`. -/
theorem npsorN_def (A : Matrix ι ι ℝ) (α₁ : ℝ) : npsorN A α₁ = A.sorN α₁ := by
  rfl

/-- Splitting identity for NPSOR: `A = (npsorM A α₁ + I + D_A) - (npsorN A α₁ + I + D_A)`. -/
theorem splitting_npsor (A : Matrix ι ι ℝ) (α₁ : ℝ) :
    A = (npsorM A α₁ + 1 + A.diagPart) - (npsorN A α₁ + 1 + A.diagPart) := by
  have hdec := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
  rw [npsorM_def, npsorN_def, sorM_def, sorN_def]
  ext i j
  have hij := congr_fun₂ hdec i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linarith

/-- Splitting left matrix for the NPAOR method: `α₁⁻¹ (D_A - β₁ L_A)`. -/
noncomputable def npaorM (A : Matrix ι ι ℝ) (α₁ β₁ : ℝ) : Matrix ι ι ℝ :=
  α₁⁻¹ • (A.diagPart - β₁ • A.strictLowerNegPart)

/-- Definitional expansion of `npaorM`. -/
theorem npaorM_def (A : Matrix ι ι ℝ) (α₁ β₁ : ℝ) :
    npaorM A α₁ β₁ = α₁⁻¹ • (A.diagPart - β₁ • A.strictLowerNegPart) := by
  rfl

/-- Splitting right matrix for the NPAOR method:
`α₁⁻¹ ((1 - α₁) D_A + (α₁ - β₁) L_A + α₁ U_A)`. -/
noncomputable def npaorN (A : Matrix ι ι ℝ) (α₁ β₁ : ℝ) : Matrix ι ι ℝ :=
  α₁⁻¹ • ((1 - α₁) • A.diagPart + (α₁ - β₁) • A.strictLowerNegPart + α₁ • A.strictUpperNegPart)

/-- Definitional expansion of `npaorN`. -/
theorem npaorN_def (A : Matrix ι ι ℝ) (α₁ β₁ : ℝ) :
    npaorN A α₁ β₁ =
      α₁⁻¹ • ((1 - α₁) • A.diagPart + (α₁ - β₁) • A.strictLowerNegPart +
        α₁ • A.strictUpperNegPart) := by
  rfl

/-- Splitting identity for NPAOR when `α₁ ≠ 0`:
`A = (npaorM A α₁ β₁ + I + D_A) - (npaorN A α₁ β₁ + I + D_A)`. -/
theorem splitting_npaor (A : Matrix ι ι ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) (β₁ : ℝ) :
    A = (npaorM A α₁ β₁ + 1 + A.diagPart) - (npaorN A α₁ β₁ + 1 + A.diagPart) := by
  have hdec := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
  rw [npaorM_def, npaorN_def]
  ext i j
  have hij := congr_fun₂ hdec i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  field_simp [hα]
  rw [hij]
  ring

/-- Splitting left matrix for the NPJ method: `D_A`. -/
def npjM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A.diagPart

/-- Definitional expansion of `npjM`. -/
theorem npjM_def (A : Matrix ι ι ℝ) : npjM A = A.diagPart := by
  rfl

/-- Splitting right matrix for the NPJ method: `L_A + U_A`. -/
def npjN (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A.strictLowerNegPart + A.strictUpperNegPart

/-- Definitional expansion of `npjN`. -/
theorem npjN_def (A : Matrix ι ι ℝ) : npjN A = A.strictLowerNegPart + A.strictUpperNegPart := by
  rfl

/-- Splitting identity for NPJ: `A = (npjM A + I + D_A) - (npjN A + I + D_A)`. -/
theorem splitting_npj (A : Matrix ι ι ℝ) :
    A = (npjM A + 1 + A.diagPart) - (npjN A + 1 + A.diagPart) := by
  have hdec := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
  rw [npjM_def, npjN_def]
  ext i j
  have hij := congr_fun₂ hdec i j
  simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
  linarith

/-- At `(α₁, β₁) = (α₁, α₁)` (`α₁ ≠ 0`), the NPAOR left splitting matrix specializes to
NPSOR. -/
theorem npaorM_self_eq_npsorM (A : Matrix ι ι ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    npaorM A α₁ α₁ = npsorM A α₁ := by
  rw [npaorM_def, npsorM_def, sorM_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hα]

/-- At `(α₁, β₁) = (α₁, α₁)` (`α₁ ≠ 0`), the NPAOR right splitting matrix specializes to
NPSOR. -/
theorem npaorN_self_eq_npsorN (A : Matrix ι ι ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) :
    npaorN A α₁ α₁ = npsorN A α₁ := by
  rw [npaorN_def, npsorN_def, sorN_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hα]
  ring

/-- At `(α₁, β₁) = (1, 1)`, the NPAOR left splitting matrix specializes to NPGS. -/
theorem npaorM_one_one_eq_npgsM (A : Matrix ι ι ℝ) : npaorM A 1 1 = npgsM A := by
  simp [npaorM_def, npgsM_def]

/-- At `(α₁, β₁) = (1, 1)`, the NPAOR right splitting matrix specializes to NPGS. -/
theorem npaorN_one_one_eq_npgsN (A : Matrix ι ι ℝ) : npaorN A 1 1 = npgsN A := by
  simp [npaorN_def, npgsN_def]

/-- At `(α₁, β₁) = (1, 0)`, the NPAOR left splitting matrix specializes to NPJ. -/
theorem npaorM_one_zero_eq_npjM (A : Matrix ι ι ℝ) : npaorM A 1 0 = npjM A := by
  simp [npaorM_def, npjM_def]

/-- At `(α₁, β₁) = (1, 0)`, the NPAOR right splitting matrix specializes to NPJ. -/
theorem npaorN_one_zero_eq_npjN (A : Matrix ι ι ℝ) : npaorN A 1 0 = npjN A := by
  simp [npaorN_def, npjN_def]

end RelaxationSplittings

section RelaxationSteps

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private lemma inv_smul_matrix_of_ne_zero {c : ℝ} (hc : c ≠ 0) (X : Matrix ι ι ℝ) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
        Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX), one_smul])
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by
      by_contra hne
      exact hnotX (Ne.isUnit hne)
    rw [Matrix.nonsing_inv_apply_not_isUnit X hnotX,
      Matrix.nonsing_inv_apply_not_isUnit (c • X)
        (by rw [Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero),
      smul_zero]

/-- One step of the New Projected Gauss–Seidel (NPGS) iteration. -/
noncomputable def npgsStep (A : Matrix ι ι ℝ) (σ x : ι → ℝ) : ι → ℝ :=
  (A.diagPart - A.strictLowerNegPart + (2 : ℝ) • 1 + A.diagPart)⁻¹ *ᵥ
    ((A.strictUpperNegPart + 1 + A.diagPart) *ᵥ x + |((A - 1) *ᵥ x + σ)| - σ)

/-- Definitional expansion of `npgsStep`. -/
theorem npgsStep_def (A : Matrix ι ι ℝ) (σ x : ι → ℝ) :
    npgsStep A σ x =
      (A.diagPart - A.strictLowerNegPart + (2 : ℝ) • 1 + A.diagPart)⁻¹ *ᵥ
        ((A.strictUpperNegPart + 1 + A.diagPart) *ᵥ x + |((A - 1) *ᵥ x + σ)| - σ) := by
  rfl

/-- `projectedStep (npgsM A) (npgsN A)` coincides with `npgsStep A`. -/
theorem projectedStep_npgs_eq (A : Matrix ι ι ℝ) (σ x : ι → ℝ) :
    projectedStep (npgsM A) (npgsN A) A σ x = npgsStep A σ x := by
  rfl

/-- One step of the (repaired) New Projected Successive Overrelaxation (NPSOR) iteration. -/
noncomputable def npsorStep (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
    (((1 - α₁) • A.diagPart + α₁ • A.strictUpperNegPart + α₁ • (1 + A.diagPart)) *ᵥ x +
      α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ)

/-- Definitional expansion of `npsorStep`. -/
theorem npsorStep_def (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ : ℝ) (x : ι → ℝ) :
    npsorStep A σ α₁ x =
      (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
        (((1 - α₁) • A.diagPart + α₁ • A.strictUpperNegPart + α₁ • (1 + A.diagPart)) *ᵥ x +
          α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ) := by
  rfl

/-- For `α₁ ≠ 0`, `projectedStep (npsorM A α₁) (npsorN A α₁)` equals `npsorStep A α₁`. -/
theorem projectedStep_npsor_eq (A : Matrix ι ι ℝ) (σ : ι → ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0)
    (x : ι → ℝ) :
    projectedStep (npsorM A α₁) (npsorN A α₁) A σ x = npsorStep A σ α₁ x := by
  let Q : Matrix ι ι ℝ :=
    A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart)
  have hQ : npsorM A α₁ + (2 : ℝ) • 1 + A.diagPart = α₁⁻¹ • Q := by
    rw [npsorM_def, sorM_def]
    ext i j
    simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hα]
    ring
  have hR : α₁ • (npsorN A α₁ + 1 + A.diagPart) =
      (1 - α₁) • A.diagPart + α₁ • A.strictUpperNegPart + α₁ • (1 + A.diagPart) := by
    rw [npsorN_def, sorN_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hα]
    ring
  rw [projectedStep_def, npsorStep_def, hQ, inv_smul_matrix_of_ne_zero (inv_ne_zero hα) Q,
    inv_inv, Matrix.smul_mulVec, ← Matrix.mulVec_smul, smul_sub, smul_add,
    ← Matrix.smul_mulVec, hR]

/-- One step of the (repaired) New Projected Accelerated Overrelaxation (NPAOR) iteration. -/
noncomputable def npaorStep (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ β₁ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  (A.diagPart - β₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
    (((1 - α₁) • A.diagPart + (α₁ - β₁) • A.strictLowerNegPart +
      α₁ • A.strictUpperNegPart + α₁ • (1 + A.diagPart)) *ᵥ x +
      α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ)

/-- Definitional expansion of `npaorStep`. -/
theorem npaorStep_def (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ β₁ : ℝ) (x : ι → ℝ) :
    npaorStep A σ α₁ β₁ x =
      (A.diagPart - β₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
        (((1 - α₁) • A.diagPart + (α₁ - β₁) • A.strictLowerNegPart +
          α₁ • A.strictUpperNegPart + α₁ • (1 + A.diagPart)) *ᵥ x +
          α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ) := by
  rfl

/-- For `α₁ ≠ 0`, `projectedStep (npaorM A α₁ β₁) (npaorN A α₁ β₁)` equals `npaorStep A α₁ β₁`.
-/
theorem projectedStep_npaor_eq (A : Matrix ι ι ℝ) (σ : ι → ℝ) {α₁ : ℝ} (hα : α₁ ≠ 0) (β₁ : ℝ)
    (x : ι → ℝ) :
    projectedStep (npaorM A α₁ β₁) (npaorN A α₁ β₁) A σ x = npaorStep A σ α₁ β₁ x := by
  let Q : Matrix ι ι ℝ :=
    A.diagPart - β₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart)
  have hQ : npaorM A α₁ β₁ + (2 : ℝ) • 1 + A.diagPart = α₁⁻¹ • Q := by
    rw [npaorM_def]
    ext i j
    simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hα]
    ring
  have hR : α₁ • (npaorN A α₁ β₁ + 1 + A.diagPart) =
      (1 - α₁) • A.diagPart + (α₁ - β₁) • A.strictLowerNegPart +
        α₁ • A.strictUpperNegPart + α₁ • (1 + A.diagPart) := by
    rw [npaorN_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hα]
    ring
  rw [projectedStep_def, npaorStep_def, hQ, inv_smul_matrix_of_ne_zero (inv_ne_zero hα) Q,
    inv_inv, Matrix.smul_mulVec, ← Matrix.mulVec_smul, smul_sub, smul_add,
    ← Matrix.smul_mulVec, hR]

/-- One step of the New Projected Jacobi (NPJ) iteration. -/
noncomputable def npjStep (A : Matrix ι ι ℝ) (σ x : ι → ℝ) : ι → ℝ :=
  (A.diagPart + (2 : ℝ) • 1 + A.diagPart)⁻¹ *ᵥ
    ((A.strictLowerNegPart + A.strictUpperNegPart + 1 + A.diagPart) *ᵥ x +
      |((A - 1) *ᵥ x + σ)| - σ)

/-- Definitional expansion of `npjStep`. -/
theorem npjStep_def (A : Matrix ι ι ℝ) (σ x : ι → ℝ) :
    npjStep A σ x =
      (A.diagPart + (2 : ℝ) • 1 + A.diagPart)⁻¹ *ᵥ
        ((A.strictLowerNegPart + A.strictUpperNegPart + 1 + A.diagPart) *ᵥ x +
          |((A - 1) *ᵥ x + σ)| - σ) := by
  rfl

/-- `projectedStep (npjM A) (npjN A)` coincides with `npjStep A`. -/
theorem projectedStep_npj_eq (A : Matrix ι ι ℝ) (σ x : ι → ℝ) :
    projectedStep (npjM A) (npjN A) A σ x = npjStep A σ x := by
  rfl

/-- At `(α₁, β₁) = (α₁, α₁)`, NPAOR specializes to NPSOR. -/
theorem npaorStep_self_eq_npsorStep (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ : ℝ) (x : ι → ℝ) :
    npaorStep A σ α₁ α₁ x = npsorStep A σ α₁ x := by
  simp [npaorStep_def, npsorStep_def]

/-- At `(α₁, β₁) = (1, 1)`, NPAOR specializes to NPGS. -/
theorem npaorStep_one_one_eq_npgsStep (A : Matrix ι ι ℝ) (σ x : ι → ℝ) :
    npaorStep A σ 1 1 x = npgsStep A σ x := by
  simp [npaorStep_def, npgsStep_def, add_assoc]

/-- At `(α₁, β₁) = (1, 0)`, NPAOR specializes to NPJ. -/
theorem npaorStep_one_zero_eq_npjStep (A : Matrix ι ι ℝ) (σ x : ι → ℝ) :
    npaorStep A σ 1 0 x = npjStep A σ x := by
  simp [npaorStep_def, npjStep_def, add_assoc]

end RelaxationSteps

end Papers.arxiv_2305_05341
