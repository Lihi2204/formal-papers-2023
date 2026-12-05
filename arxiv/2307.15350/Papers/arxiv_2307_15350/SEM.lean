module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Random-Coefficient Structural Equation Models and Shift Spaces

Formalization of Section 2 (`\ref{sec:outofsamplerisk}`) of Philip Kennerberg and Ernst C. Wit,
*Optimal worst-risk minimization in structural equation models with random coefficients*
(`arXiv:2307.15350v1`), covering the random-coefficient SEM, its nonlinear embedding and dimension
extension, the shift spaces $C^\gamma_w(B)$ and Proposition 1, and counterexamples to printed errors
in Sections 2.1 and 2.2.

## Main declarations

- **SEM (Section 2)**: `semSolution`, `semTarget`, `semCovariate`, `semSolution_eq_iff`,
  `semSolution_ae_unique`.
- **Nonlinear embedding (Section 2.1)**: `canonicalNoise`, `canonicalShift`,
  `canonicalShiftMatrix`, `det_canonicalShiftMatrix`, `fitTransferMatrix_eq_iff`,
  `nonLinearResponseMatrix`, `fitTransferMatrix_solves_nonlinear`,
  `fitTransferMatrix_wrong_order_counterexample`, `extendNonLinearMap`, `extendVecZero`,
  `extendVecWith`, `fitTransferMatrix_extended_solves_nonlinear`.
- **Shift spaces & Proposition 1 (Section 2.2)**: `sigmaMatrix`, `secondMoment`,
  `setSecondMoment`, `condCrossMoment`, `condSecondMoment`, `InShiftSpaceDir`,
  `inShiftSpaceDir_const_iff`, `inShiftSpaceDir_simple_iff`, `inShiftSpaceDir_indep_iff`,
  `inShiftSpaceDir_indep_family_iff`, `condExp_mul_of_indep`, `condExp_dotProduct_of_indep`,
  `condExp_dotProduct_of_measurable`, `prop1_part3_counterexample`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v1`):

- Section 2 (`\eqref{SEMA}`, `\eqref{SEMO}`, lines 79–109): `semSolution`, `semTarget`,
  `semCovariate`, `semSolution_eq_iff`, `semSolution_ae_unique`.
- Section 2.1 (`\eqref{SSA}`, `\eqref{CD}`, `\eqref{kpplus1}`, lines 110–246):
  `canonicalNoise`, `canonicalShift`, `canonicalShiftMatrix`, `det_canonicalShiftMatrix`,
  `fitTransferMatrix_eq_iff`, `nonLinearResponseMatrix`, `fitTransferMatrix_solves_nonlinear`,
  `fitTransferMatrix_wrong_order_counterexample`, `extendNonLinearMap`, `extendVecZero`,
  `extendVecWith`, `fitTransferMatrix_extended_solves_nonlinear`.
- Section 2.2 (`\eqref{A}`, `\eqref{shiftspace}`, Proposition 1, lines 275–336):
  `sigmaMatrix`, `secondMoment`, `setSecondMoment`, `condCrossMoment`, `condSecondMoment`,
  `InShiftSpaceDir`, `inShiftSpaceDir_const_iff`, `inShiftSpaceDir_simple_iff`,
  `inShiftSpaceDir_indep_iff`, `inShiftSpaceDir_indep_family_iff`, `condExp_mul_of_indep`,
  `condExp_dotProduct_of_indep`, `condExp_dotProduct_of_measurable`,
  `prop1_part3_counterexample`.

## Formalization Notes

1. Section 2.1 (lines 146, 228): printed $B = I - D^{-1} C$ reverses the matrix product; the exact
   inverse of $(I - B)^{-1} C = D$ is $B = I - C D^{-1}$ (`fitTransferMatrix_eq_iff`,
   `fitTransferMatrix_wrong_order_counterexample`).
2. Section 2.2, Proposition 1 part 3 (lines 319, 327–334): under $(\varepsilon, A) \perp B$ and
   $\varepsilon \perp A$, $\mathbb{E}[\varepsilon \cdot A \mid B] =
   \mathbb{E}[\varepsilon] \cdot \mathbb{E}[A]$ a.s. (`condExp_dotProduct_of_indep`) rather than
   $\varepsilon \cdot \mathbb{E}[A] = 0$ (`prop1_part3_counterexample`), which requires
   $\varepsilon$ to be $\sigma(B)$-measurable (`condExp_dotProduct_of_measurable`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Section 1: Random-coefficient structural equation model -/

section SEM

variable {Ω : Type*} {p : ℕ}

/-- Explicit solution $Z = (I - B(\omega))^{-1}(\varepsilon(\omega) + A(\omega))$ to the
random-coefficient structural equation model. -/
noncomputable def semSolution (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ε A : Ω → Fin (p + 1) → ℝ) (ω : Ω) : Fin (p + 1) → ℝ :=
  (1 - B ω)⁻¹ *ᵥ (ε ω + A ω)

lemma semSolution_def (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ε A : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    semSolution B ε A ω = (1 - B ω)⁻¹ *ᵥ (ε ω + A ω) := rfl

@[simp, grind =]
lemma semSolution_apply (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ε A : Ω → Fin (p + 1) → ℝ) (ω : Ω) (i : Fin (p + 1)) :
    semSolution B ε A ω i = ((1 - B ω)⁻¹ *ᵥ (ε ω + A ω)) i := rfl

/-- Target variable $Y = Z_0$ extracted from a $(p+1)$-dimensional SEM vector $Z$. -/
def semTarget (Z : Ω → Fin (p + 1) → ℝ) (ω : Ω) : ℝ := Z ω 0

lemma semTarget_def (Z : Ω → Fin (p + 1) → ℝ) (ω : Ω) : semTarget Z ω = Z ω 0 := rfl

@[simp, grind =]
lemma semTarget_apply (Z : Ω → Fin (p + 1) → ℝ) (ω : Ω) : semTarget Z ω = Z ω 0 := rfl

/-- Covariate vector $X = (Z_1, \dots, Z_p)$ extracted from a $(p+1)$-dimensional SEM vector
$Z$. -/
def semCovariate (Z : Ω → Fin (p + 1) → ℝ) (ω : Ω) : Fin p → ℝ := fun j ↦ Z ω j.succ

lemma semCovariate_def (Z : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    semCovariate Z ω = fun j ↦ Z ω j.succ := rfl

@[simp, grind =]
lemma semCovariate_apply (Z : Ω → Fin (p + 1) → ℝ) (ω : Ω) (j : Fin p) :
    semCovariate Z ω j = Z ω j.succ := rfl

/-- Pointwise equivalence between $z = B(\omega) z + \varepsilon(\omega) + A(\omega)$ and
$z = \mathrm{semSolution}\,B\,\varepsilon\,A\,\omega$ whenever $\det(I - B(\omega))$ is a
unit. -/
theorem semSolution_eq_iff {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {ε A : Ω → Fin (p + 1) → ℝ} {ω : Ω} (hB : IsUnit (1 - B ω).det)
    {z : Fin (p + 1) → ℝ} :
    z = B ω *ᵥ z + ε ω + A ω ↔ z = semSolution B ε A ω := by
  have hmul : (1 - B ω) *ᵥ z = ε ω + A ω ↔ z = (1 - B ω)⁻¹ *ᵥ (ε ω + A ω) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc z = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) *ᵥ z := by simp
        _ = ((1 - B ω)⁻¹ * (1 - B ω)) *ᵥ z := by rw [Matrix.nonsing_inv_mul _ hB]
        _ = (1 - B ω)⁻¹ *ᵥ ((1 - B ω) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = (1 - B ω)⁻¹ *ᵥ (ε ω + A ω) := by rw [h]
    · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  rw [semSolution_def, ← hmul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add,
    add_comm (ε ω + A ω) (B ω *ᵥ z), ← add_assoc]

/-- Almost-sure uniqueness of solutions to the random-coefficient SEM when $I - B(\omega)$ is
invertible almost surely. -/
theorem semSolution_ae_unique [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} {ε A Z : Ω → Fin (p + 1) → ℝ}
    (hB : ∀ᵐ ω ∂μ, IsUnit (1 - B ω).det)
    (hZ : ∀ᵐ ω ∂μ, Z ω = B ω *ᵥ Z ω + ε ω + A ω) :
    Z =ᵐ[μ] semSolution B ε A := by
  filter_upwards [hB, hZ] with ω hBω hZω; exact (semSolution_eq_iff hBω).mp hZω

end SEM

/-! ### Section 2: Nonlinear interpretation of the random transfer matrix -/

section NonlinearInterpretation

/-- Canonical deterministic noise vector $\varepsilon = (1, 0, \dots, 0) \in \mathbb{R}^{p+1}$. -/
def canonicalNoise (p : ℕ) : Fin (p + 1) → ℝ := Pi.single 0 1

lemma canonicalNoise_def (p : ℕ) : canonicalNoise p = Pi.single 0 1 := rfl

@[simp, grind =]
lemma canonicalNoise_apply_zero (p : ℕ) : canonicalNoise p 0 = 1 := by simp [canonicalNoise]

@[simp, grind =]
lemma canonicalNoise_apply_succ (p : ℕ) (j : Fin p) : canonicalNoise p j.succ = 0 := by
  simp [canonicalNoise]

/-- Canonical deterministic shift vector $A_i = e_{i+1} \in \mathbb{R}^{p+1}$ for
$i \in \mathrm{Fin}\,p$. -/
def canonicalShift (p : ℕ) (i : Fin p) : Fin (p + 1) → ℝ := Pi.single i.succ 1

lemma canonicalShift_def (p : ℕ) (i : Fin p) : canonicalShift p i = Pi.single i.succ 1 := rfl

@[simp, grind =]
lemma canonicalShift_apply_zero (p : ℕ) (i : Fin p) : canonicalShift p i 0 = 0 := by
  simp [canonicalShift]

@[simp, grind =]
lemma canonicalShift_apply_succ (p : ℕ) (i j : Fin p) :
    canonicalShift p i j.succ = if j = i then 1 else 0 := by
  simp [canonicalShift, Pi.single_apply]

/-- Canonical $(p+1) \times (p+1)$ matrix $C = [\varepsilon; \varepsilon + A_1; \dots;
\varepsilon + A_p]$. -/
def canonicalShiftMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun r c ↦ Fin.cases (canonicalNoise p r)
    (fun i ↦ canonicalNoise p r + canonicalShift p i r) c

lemma canonicalShiftMatrix_def (p : ℕ) :
    canonicalShiftMatrix p = Matrix.of fun r c ↦ Fin.cases (canonicalNoise p r)
      (fun i ↦ canonicalNoise p r + canonicalShift p i r) c := rfl

@[simp, grind =]
lemma canonicalShiftMatrix_apply_zero (p : ℕ) (r : Fin (p + 1)) :
    canonicalShiftMatrix p r 0 = canonicalNoise p r := rfl

@[simp, grind =]
lemma canonicalShiftMatrix_apply_succ (p : ℕ) (r : Fin (p + 1)) (i : Fin p) :
    canonicalShiftMatrix p r i.succ = canonicalNoise p r + canonicalShift p i r := rfl

/-- The canonical shift matrix $C$ has determinant $1$ (and hence full rank). -/
theorem det_canonicalShiftMatrix (p : ℕ) : (canonicalShiftMatrix p).det = 1 := by
  have htri : (canonicalShiftMatrix p).IsUpperTriangular := by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
    · exact False.elim (Nat.not_lt_zero _ hij)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · simp
      · simp [Fin.ne_of_gt (Fin.succ_lt_succ_iff.mp hij)]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩ <;> simp

/-- Matrix inversion equivalence for fitting the transfer matrix: for invertible $C, D$,
$(I - B)^{-1} C = D$ with $I - B$ invertible holds if and only if $B = I - C D^{-1}$. -/
theorem fitTransferMatrix_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {B C D : Matrix n n ℝ} (hC : IsUnit C.det) (hD : IsUnit D.det) :
    ((1 - B)⁻¹ * C = D ∧ IsUnit (1 - B).det) ↔ B = 1 - C * D⁻¹ := by
  constructor
  · rintro ⟨hEq, hB⟩
    have h1 : C = (1 - B) * D := by
      rw [← hEq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]
    have h2 : C * D⁻¹ = 1 - B := by
      rw [h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD, Matrix.mul_one]
    calc B = 1 - (1 - B) := (sub_sub_cancel 1 B).symm
      _ = 1 - C * D⁻¹ := by rw [h2]
  · intro hB
    have hsub : 1 - B = C * D⁻¹ := by rw [hB, sub_sub_cancel]
    have hdet : IsUnit (1 - B).det := by
      rw [hsub, Matrix.det_mul]; exact hC.mul (D.isUnit_nonsing_inv_det hD)
    refine ⟨?_, hdet⟩
    have hinv : (1 - B)⁻¹ = D * C⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [hsub, Matrix.mul_assoc, ← Matrix.mul_assoc D⁻¹ D C⁻¹, Matrix.nonsing_inv_mul _ hD,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ hC]
    rw [hinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hC, Matrix.mul_one]

/-- Response matrix $D(\omega)$ whose columns are $f(Z_i(\omega) + \tilde{A}_i(\omega)) +
\eta_i(\omega)$ for $0 \le i \le p$. -/
def nonLinearResponseMatrix {Ω : Type*} {p : ℕ}
    (f : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ))
    (Z A_tilde η : Fin (p + 1) → Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun r i ↦ (f (Z i ω + A_tilde i ω) + η i ω) r

lemma nonLinearResponseMatrix_def {Ω : Type*} {p : ℕ}
    (f : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ))
    (Z A_tilde η : Fin (p + 1) → Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    nonLinearResponseMatrix f Z A_tilde η ω =
      Matrix.of fun r i ↦ (f (Z i ω + A_tilde i ω) + η i ω) r := rfl

@[simp, grind =]
lemma nonLinearResponseMatrix_apply {Ω : Type*} {p : ℕ}
    (f : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ))
    (Z A_tilde η : Fin (p + 1) → Ω → Fin (p + 1) → ℝ) (ω : Ω) (r i : Fin (p + 1)) :
    nonLinearResponseMatrix f Z A_tilde η ω r i = (f (Z i ω + A_tilde i ω) + η i ω) r := rfl

/-- Fitting $B(\omega) = I - C D(\omega)^{-1}$ solves the $(p+1)$ nonlinear systems
$Z_i(\omega) = f(Z_i(\omega) + \tilde{A}_i(\omega)) + \eta_i(\omega)$ as a linear
random-coefficient SEM with deterministic noise $\varepsilon = e_0$ and shifts
$0, e_1, \dots, e_p$. -/
theorem fitTransferMatrix_solves_nonlinear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} (f : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ))
    (Z A_tilde η : Fin (p + 1) → Ω → Fin (p + 1) → ℝ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω = f (Z i ω + A_tilde i ω) + η i ω)
    (hD : ∀ᵐ ω ∂μ, IsUnit (nonLinearResponseMatrix f Z A_tilde η ω).det) :
    let B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun ω ↦ 1 - canonicalShiftMatrix p * (nonLinearResponseMatrix f Z A_tilde η ω)⁻¹
    (∀ᵐ ω ∂μ, IsUnit (1 - B ω).det) ∧
      ∀ i : Fin (p + 1),
        semSolution B (fun _ ↦ canonicalNoise p) (fun _ ↦ Fin.cases 0 (canonicalShift p) i)
          =ᵐ[μ] Z i := by
  intro B
  have hC : IsUnit (canonicalShiftMatrix p).det := by
    rw [det_canonicalShiftMatrix]; exact isUnit_one
  have hfit : ∀ᵐ ω ∂μ,
      (1 - B ω)⁻¹ * canonicalShiftMatrix p = nonLinearResponseMatrix f Z A_tilde η ω ∧
        IsUnit (1 - B ω).det := hD.mono fun ω hDω ↦ (fitTransferMatrix_eq_iff hC hDω).mpr rfl
  refine ⟨hfit.mono fun ω hω ↦ hω.2, fun i ↦ ?_⟩
  filter_upwards [hfit, hZ i] with ω ⟨hmat, _⟩ hZi
  ext r
  have hcol := congrFun (congrFun hmat r) i
  rw [Matrix.mul_apply] at hcol
  simp only [semSolution_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
  have hrhs : ∑ x : Fin (p + 1),
      (1 - B ω)⁻¹ r x * (canonicalNoise p x + Fin.cases 0 (canonicalShift p) i x) =
      ∑ x : Fin (p + 1), (1 - B ω)⁻¹ r x * canonicalShiftMatrix p x i :=
    Finset.sum_congr rfl fun x _ ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
  rw [hrhs, hcol, nonLinearResponseMatrix_apply, ← hZi]

/-- Concrete $2 \times 2$ counterexample refuting the printed order $B = I - D^{-1} C$ in lines 146
and 228 of `arXiv:2307.15350v1`: for $C = \mathrm{canonicalShiftMatrix}\,1$ and
$D = \bigl[\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\bigr]$, both $C, D$ and $I - B$
are invertible, yet $(I - B)^{-1} C \neq D$. -/
theorem fitTransferMatrix_wrong_order_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := canonicalShiftMatrix 1
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1 - D⁻¹ * C
    IsUnit C.det ∧ IsUnit D.det ∧ IsUnit (1 - B).det ∧ (1 - B)⁻¹ * C ≠ D := by
  intro C D B
  have huC : IsUnit C.det := by rw [det_canonicalShiftMatrix 1]; exact isUnit_one
  have huD : IsUnit D.det := by
    have hD : D.det = 1 := by rw [Matrix.det_fin_two]; norm_num [D]
    rw [hD]; exact isUnit_one
  have hsub : 1 - B = D⁻¹ * C := by simp [B]
  have huB : IsUnit (1 - B).det := by
    rw [hsub, Matrix.det_mul]; exact (D.isUnit_nonsing_inv_det huD).mul huC
  refine ⟨huC, huD, huB, ?_⟩
  have hinv : (1 - B)⁻¹ = C⁻¹ * D := Matrix.inv_eq_right_inv <| by
    rw [hsub, Matrix.mul_assoc, ← Matrix.mul_assoc C C⁻¹ D, Matrix.mul_nonsing_inv _ huC,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ huD]
  have hC00 : C 0 0 = 1 := by
    rw [show C 0 0 = canonicalNoise 1 0 from canonicalShiftMatrix_apply_zero 1 0,
      canonicalNoise_apply_zero]
  have hC01 : C 0 1 = 1 := by
    rw [show C 0 1 = canonicalNoise 1 0 + canonicalShift 1 0 0 from
      canonicalShiftMatrix_apply_succ 1 0 0, canonicalNoise_apply_zero, canonicalShift_apply_zero]
    norm_num
  have hC10 : C 1 0 = 0 := by
    rw [show C 1 0 = canonicalNoise 1 (0 : Fin 1).succ from canonicalShiftMatrix_apply_zero 1 1,
      canonicalNoise_apply_succ]
  have hC11 : C 1 1 = 1 := by
    rw [show C 1 1 = canonicalNoise 1 (0 : Fin 1).succ + canonicalShift 1 0 (0 : Fin 1).succ from
      canonicalShiftMatrix_apply_succ 1 1 0, canonicalNoise_apply_succ, canonicalShift_apply_succ]
    simp
  have hCinv : C⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0 :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hC00, hC01, hC10, hC11]
  intro hEq
  have h00 := congrFun (congrFun hEq 0) 0
  rw [hinv, Matrix.mul_assoc, hCinv] at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, D] at h00
  rw [hC00, hC10] at h00; norm_num at h00

/-- Zero-padded extension of a nonlinear map $f : \mathbb{R}^{p+1} \to \mathbb{R}^{p+1}$ to
$\mathbb{R}^k$ for $p + 1 \le k$. -/
def extendNonLinearMap {p k : ℕ} (hk : p + 1 ≤ k)
    (f : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ)) (z : Fin k → ℝ) : Fin k → ℝ :=
  fun l ↦ if h : l.val < p + 1 then
    f (fun r ↦ z ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) ⟨l.val, h⟩
  else 0

/-- Zero-padded extension of a vector in $\mathbb{R}^{p+1}$ to $\mathbb{R}^k$. -/
def extendVecZero {p : ℕ} (k : ℕ) (v : Fin (p + 1) → ℝ) : Fin k → ℝ :=
  fun l ↦ if h : l.val < p + 1 then v ⟨l.val, h⟩ else 0

/-- Tail-extended vector in $\mathbb{R}^k$ matching $v$ on the first $p + 1$ coordinates and
`tail` on the remaining coordinates. -/
def extendVecWith {p k : ℕ} (v : Fin (p + 1) → ℝ) (tail : Fin k → ℝ) : Fin k → ℝ :=
  fun l ↦ if h : l.val < p + 1 then v ⟨l.val, h⟩ else tail l

/-- Extending $k = q + 1 \ge p + 1$ nonlinear systems by auxiliary coordinates solves the $(q+1)
\times (q+1)$ linear SEM and recovers the original $p + 1$ coordinates of every $Z_i$. -/
theorem fitTransferMatrix_extended_solves_nonlinear {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} (hq : p + 1 ≤ q + 1)
    (f : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ))
    (Z A_tilde η : Fin (q + 1) → Ω → Fin (p + 1) → ℝ)
    (extraNoise : Fin (q + 1) → Ω → Fin (q + 1) → ℝ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω = f (Z i ω + A_tilde i ω) + η i ω)
    (hD : ∀ᵐ ω ∂μ, IsUnit (nonLinearResponseMatrix (extendNonLinearMap hq f)
      (fun i ω ↦ extendVecWith (Z i ω) (extraNoise i ω))
      (fun i ω ↦ extendVecZero (q + 1) (A_tilde i ω))
      (fun i ω ↦ extendVecWith (η i ω) (extraNoise i ω)) ω).det) :
    let Z' : Fin (q + 1) → Ω → Fin (q + 1) → ℝ :=
      fun i ω ↦ extendVecWith (Z i ω) (extraNoise i ω)
    let A_tilde' : Fin (q + 1) → Ω → Fin (q + 1) → ℝ :=
      fun i ω ↦ extendVecZero (q + 1) (A_tilde i ω)
    let η' : Fin (q + 1) → Ω → Fin (q + 1) → ℝ :=
      fun i ω ↦ extendVecWith (η i ω) (extraNoise i ω)
    let D' := nonLinearResponseMatrix (extendNonLinearMap hq f) Z' A_tilde' η'
    let B' : Ω → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      fun ω ↦ 1 - canonicalShiftMatrix q * (D' ω)⁻¹
    (∀ᵐ ω ∂μ, IsUnit (1 - B' ω).det) ∧
      ∀ i : Fin (q + 1),
        (fun ω (r : Fin (p + 1)) ↦
          semSolution B' (fun _ ↦ canonicalNoise q) (fun _ ↦ Fin.cases 0 (canonicalShift q) i)
            ω ⟨r.val, Nat.lt_of_lt_of_le r.isLt hq⟩) =ᵐ[μ] Z i := by
  intro Z' A_tilde' η' D' B'
  have hZ' : ∀ i, ∀ᵐ ω ∂μ,
      Z' i ω = extendNonLinearMap hq f (Z' i ω + A_tilde' i ω) + η' i ω := fun i ↦ by
    filter_upwards [hZ i] with ω hZi
    ext l
    by_cases hl : l.val < p + 1
    · have harg : (fun r : Fin (p + 1) ↦
          (Z' i ω + A_tilde' i ω) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hq⟩) =
          Z i ω + A_tilde i ω := by
        ext r; simp [Z', A_tilde', extendVecWith, extendVecZero, r.isLt]
      have hcoord := congrFun hZi ⟨l.val, hl⟩
      simp only [Z', η', extendVecWith, extendNonLinearMap, Pi.add_apply, hl, ↓reduceDIte]
      change Z i ω ⟨l.val, hl⟩ = f (fun r : Fin (p + 1) ↦
        (Z' i ω + A_tilde' i ω) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hq⟩) ⟨l.val, hl⟩ +
          η i ω ⟨l.val, hl⟩
      rw [harg]; exact hcoord
    · simp [Z', η', extendVecWith, extendNonLinearMap, hl]
  obtain ⟨hB', hsol⟩ := fitTransferMatrix_solves_nonlinear (extendNonLinearMap hq f) Z' A_tilde' η'
    hZ' hD
  refine ⟨hB', fun i ↦ ?_⟩
  filter_upwards [hsol i] with ω hω
  ext r
  have hcr := congrFun hω ⟨r.val, Nat.lt_of_lt_of_le r.isLt hq⟩
  dsimp only [Z', extendVecWith] at hcr
  rw [dite_eq_left r.isLt] at hcr
  exact hcr

end NonlinearInterpretation

/-! ### Section 3: Shift spaces and Proposition 1 -/

section ShiftSpace

variable {Ω : Type*} {p : ℕ}

/-- Pullback $\sigma$-algebra $\sigma(B)$ generated by a random $(p+1)\times(p+1)$ matrix $B$. -/
@[instance_reducible]
def sigmaMatrix (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap B inferInstance

lemma sigmaMatrix_def (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    sigmaMatrix B = MeasurableSpace.comap B inferInstance := rfl

lemma sigmaMatrix_le [MeasurableSpace Ω] {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hB : Measurable B) : sigmaMatrix B ≤ ‹MeasurableSpace Ω› := hB.comap_le

lemma measurable_sigmaMatrix (B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    Measurable[sigmaMatrix B] B := comap_measurable B

/-- Uncentered second-moment matrix $\mathbb{E}[A A^\top]$ for $A : \Omega \to \mathbb{R}^{p+1}$.
-/
noncomputable def secondMoment [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Fin (p + 1) → ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, A ω i * A ω j ∂μ

lemma secondMoment_def [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Fin (p + 1) → ℝ) :
    secondMoment μ A = Matrix.of fun i j ↦ ∫ ω, A ω i * A ω j ∂μ := rfl

@[simp, grind =]
lemma secondMoment_apply [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Fin (p + 1) → ℝ)
    (i j : Fin (p + 1)) : secondMoment μ A i j = ∫ ω, A ω i * A ω j ∂μ := rfl

/-- Restricted second-moment matrix $\mathbb{E}[A A^\top \mathbf{1}_s]$ on a set $s \subseteq
\Omega$. -/
noncomputable def setSecondMoment [MeasurableSpace Ω] (μ : Measure Ω) (s : Set Ω)
    (A : Ω → Fin (p + 1) → ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ ∫ ω in s, A ω i * A ω j ∂μ

lemma setSecondMoment_def [MeasurableSpace Ω] (μ : Measure Ω) (s : Set Ω)
    (A : Ω → Fin (p + 1) → ℝ) :
    setSecondMoment μ s A = Matrix.of fun i j ↦ ∫ ω in s, A ω i * A ω j ∂μ := rfl

@[simp, grind =]
lemma setSecondMoment_apply [MeasurableSpace Ω] (μ : Measure Ω) (s : Set Ω)
    (A : Ω → Fin (p + 1) → ℝ) (i j : Fin (p + 1)) :
    setSecondMoment μ s A i j = ∫ ω in s, A ω i * A ω j ∂μ := rfl

/-- Conditional cross-second-moment matrix $\mathbb{E}[A_1 A_2^\top \mid m_B](\omega)$. -/
noncomputable def condCrossMoment {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (A₁ A₂ : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ μ[fun ω' ↦ A₁ ω' i * A₂ ω' j | mB] ω

lemma condCrossMoment_def {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (A₁ A₂ : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    condCrossMoment μ mB A₁ A₂ ω =
      Matrix.of fun i j ↦ μ[fun ω' ↦ A₁ ω' i * A₂ ω' j | mB] ω := rfl

@[simp, grind =]
lemma condCrossMoment_apply {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (A₁ A₂ : Ω → Fin (p + 1) → ℝ) (ω : Ω) (i j : Fin (p + 1)) :
    condCrossMoment μ mB A₁ A₂ ω i j = μ[fun ω' ↦ A₁ ω' i * A₂ ω' j | mB] ω := rfl

/-- Conditional second-moment matrix $\mathbb{E}[A A^\top \mid m_B](\omega)$. -/
noncomputable def condSecondMoment {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (A : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ μ[fun ω' ↦ A ω' i * A ω' j | mB] ω

lemma condSecondMoment_def {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (A : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    condSecondMoment μ mB A ω = Matrix.of fun i j ↦ μ[fun ω' ↦ A ω' i * A ω' j | mB] ω := rfl

@[simp, grind =]
lemma condSecondMoment_apply {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (A : Ω → Fin (p + 1) → ℝ) (ω : Ω) (i j : Fin (p + 1)) :
    condSecondMoment μ mB A ω i j = μ[fun ω' ↦ A ω' i * A ω' j | mB] ω := rfl

/-- Directional shift-space membership $A \in C^\gamma_w(B)$: $\mathbb{E}[A A^\top \mid B]
\preceq \gamma \mathbb{E}[A_w A_w^\top \mid B]$ almost surely. -/
def InShiftSpaceDir {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω) (mB : MeasurableSpace Ω)
    (γ : ℝ) (A_w A : Ω → Fin (p + 1) → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, (γ • condSecondMoment μ mB A_w ω - condSecondMoment μ mB A ω).PosSemidef

lemma inShiftSpaceDir_def {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (γ : ℝ) (A_w A : Ω → Fin (p + 1) → ℝ) :
    InShiftSpaceDir μ mB γ A_w A ↔
      ∀ᵐ ω ∂μ, (γ • condSecondMoment μ mB A_w ω - condSecondMoment μ mB A ω).PosSemidef :=
  Iff.rfl

private lemma isSymm_condSecondMoment {_m₀ : MeasurableSpace Ω} (μ : Measure[_m₀] Ω)
    (mB : MeasurableSpace Ω) (A : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
    (condSecondMoment μ mB A ω).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, condSecondMoment_apply]
  rw [show (fun ω' ↦ A ω' j * A ω' i) = fun ω' ↦ A ω' i * A ω' j from funext fun _ ↦ mul_comm _ _]

private lemma isSymm_setSecondMoment [MeasurableSpace Ω] (μ : Measure Ω) (s : Set Ω)
    (A : Ω → Fin (p + 1) → ℝ) : (setSecondMoment μ s A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, setSecondMoment_apply]
  rw [show (fun ω ↦ A ω j * A ω i) = fun ω ↦ A ω i * A ω j from funext fun _ ↦ mul_comm _ _]

private lemma posSemidef_of_rat_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian)
    (hq : ∀ q : Fin n → ℚ, 0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (q i : ℝ))) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ ?_
  simp only [star_trivial]
  have hclosed : IsClosed {v : Fin n → ℝ | 0 ≤ v ⬝ᵥ A *ᵥ v} :=
    isClosed_le continuous_const (by simp only [dotProduct, Matrix.mulVec]; fun_prop)
  exact (hclosed.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hq q))
    ((DenseRange.piMap fun _ ↦ Rat.denseRange_cast) x)

private lemma measurable_const_on_fiber {β : Type*} [MeasurableSpace β] {B : Ω → β}
    {g : Ω → ℝ} (hg : Measurable[MeasurableSpace.comap B inferInstance] g)
    {ω₁ ω₂ : Ω} (hB : B ω₁ = B ω₂) : g ω₁ = g ω₂ := by
  obtain ⟨S, -, hS⟩ := hg (measurableSet_singleton (g ω₁))
  have h1 : ω₁ ∈ B ⁻¹' S := by rw [hS]; exact Set.mem_singleton _
  have h2 : ω₂ ∈ B ⁻¹' S := by simpa [Set.mem_preimage, hB] using h1
  rw [hS] at h2
  exact (Set.mem_singleton_iff.mp h2).symm

private lemma aemeasurable_vec_of_memLp [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Fin (p + 1) → ℝ} (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 μ) : AEMeasurable A μ :=
  aemeasurable_pi_iff.mpr fun i ↦ (hA i).aestronglyMeasurable.aemeasurable

private lemma integrable_coord_mul [MeasurableSpace Ω] {μ : Measure Ω}
    {A₁ A₂ : Ω → Fin (p + 1) → ℝ}
    (hA₁ : ∀ i, MemLp (fun ω ↦ A₁ ω i) 2 μ) (hA₂ : ∀ i, MemLp (fun ω ↦ A₂ ω i) 2 μ)
    (i j : Fin (p + 1)) : Integrable (fun ω ↦ A₁ ω i * A₂ ω j) μ :=
  (hA₁ i).integrable_mul (hA₂ j)

/-- **Proposition 1, part 1**: when $B$ is deterministic ($B \equiv B_0$), directional shift-space
membership reduces to the unconditional Loewner inequality
$\mathbb{E}[A A^\top] \preceq \gamma \mathbb{E}[A_w A_w^\top]$. -/
theorem inShiftSpaceDir_const_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    {B₀ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : B = fun _ ↦ B₀)
    {γ : ℝ} {A_w A : Ω → Fin (p + 1) → ℝ} :
    InShiftSpaceDir μ (sigmaMatrix B) γ A_w A ↔
      (γ • secondMoment μ A_w - secondMoment μ A).PosSemidef := by
  have hmB : sigmaMatrix B = ⊥ := by rw [sigmaMatrix_def, hB]; exact MeasurableSpace.comap_const B₀
  have hcond (X : Ω → Fin (p + 1) → ℝ) (ω : Ω) :
      condSecondMoment μ (sigmaMatrix B) X ω = secondMoment μ X := by
    ext i j; simp only [condSecondMoment_apply, secondMoment_apply, hmB]
    exact congrFun (condExp_bot (μ := μ) fun ω' ↦ X ω' i * X ω' j) ω
  simp only [inShiftSpaceDir_def, hcond, Filter.eventually_const]

/-- **Proposition 1, part 2**: when $B$ is measurable and takes finitely many values $B_1, \dots,
B_m$, directional shift-space membership is equivalent to the $m$ fibrewise restricted Loewner
inequalities $\mathbb{E}[A A^\top \mathbf{1}_{\{B = B_l\}}] \preceq
\gamma \mathbb{E}[A_w A_w^\top \mathbf{1}_{\{B = B_l\}}]$. -/
theorem inShiftSpaceDir_simple_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {m : ℕ} (B_vals : Fin m → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hvals : ∀ ω, ∃ l, B ω = B_vals l) {γ : ℝ} {A_w A : Ω → Fin (p + 1) → ℝ}
    (hAw : ∀ i, MemLp (fun ω ↦ A_w ω i) 2 μ) (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 μ) :
    InShiftSpaceDir μ (sigmaMatrix B) γ A_w A ↔
      ∀ l : Fin m, (γ • setSecondMoment μ {ω | B ω = B_vals l} A_w -
        setSecondMoment μ {ω | B ω = B_vals l} A).PosSemidef := by
  have hmB : sigmaMatrix B ≤ ‹MeasurableSpace Ω› := sigmaMatrix_le hB
  have hE_meas (l : Fin m) : MeasurableSet[sigmaMatrix B] {ω | B ω = B_vals l} :=
    ⟨{B_vals l}, measurableSet_singleton _, rfl⟩
  have hset_quad (l : Fin m) (x : Fin (p + 1) → ℝ) :
      x ⬝ᵥ (γ • setSecondMoment μ {ω | B ω = B_vals l} A_w -
        setSecondMoment μ {ω | B ω = B_vals l} A) *ᵥ x =
      ∫ ω in {ω | B ω = B_vals l},
        x ⬝ᵥ (γ • condSecondMoment μ (sigmaMatrix B) A_w ω -
          condSecondMoment μ (sigmaMatrix B) A ω) *ᵥ x ∂μ := by
    let E := {ω | B ω = B_vals l}
    have h_ce_int (X : Ω → Fin (p + 1) → ℝ) (i j : Fin (p + 1)) :
        IntegrableOn (fun ω ↦ μ[fun ω' ↦ X ω' i * X ω' j | sigmaMatrix B] ω) E μ :=
      integrable_condExp.integrableOn
    have hsum_eq (X : Ω → Fin (p + 1) → ℝ)
        (hX : ∀ i j, Integrable (fun ω ↦ X ω i * X ω j) μ) :
        x ⬝ᵥ setSecondMoment μ E X *ᵥ x =
          ∫ ω in E, x ⬝ᵥ condSecondMoment μ (sigmaMatrix B) X ω *ᵥ x ∂μ := by
      simp only [dotProduct, Matrix.mulVec, setSecondMoment_apply, condSecondMoment_apply,
        Finset.mul_sum]
      symm
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((h_ce_int X i j).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ ((h_ce_int X i j).mul_const _).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      simp_rw [← mul_assoc]
      rw [integral_mul_const, setIntegral_condExp hmB (hX i j) (hE_meas l)]
      ring
    have h_i (X : Ω → Fin (p + 1) → ℝ) : IntegrableOn
        (fun ω ↦ x ⬝ᵥ condSecondMoment μ (sigmaMatrix B) X ω *ᵥ x) E μ := by
      simp only [dotProduct, Matrix.mulVec, condSecondMoment_apply, Finset.mul_sum]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((h_ce_int X i j).mul_const _).const_mul _
    have hpt : (fun ω ↦ x ⬝ᵥ (γ • condSecondMoment μ (sigmaMatrix B) A_w ω -
        condSecondMoment μ (sigmaMatrix B) A ω) *ᵥ x) =
        fun ω ↦ γ * (x ⬝ᵥ condSecondMoment μ (sigmaMatrix B) A_w ω *ᵥ x) -
          x ⬝ᵥ condSecondMoment μ (sigmaMatrix B) A ω *ᵥ x := by
      funext ω; simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hpt, integral_sub ((h_i A_w).const_mul γ) (h_i A), integral_const_mul,
      ← hsum_eq A_w (integrable_coord_mul hAw hAw), ← hsum_eq A (integrable_coord_mul hA hA)]
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]; rfl
  constructor
  · intro h l
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      (((isSymm_setSecondMoment μ _ A_w).smul γ).sub (isSymm_setSecondMoment μ _ A))) fun x ↦ ?_
    simp only [star_trivial]; rw [hset_quad l x]
    have hae : ∀ᵐ ω ∂(μ.restrict {ω | B ω = B_vals l}), 0 ≤ x ⬝ᵥ (γ • condSecondMoment μ
        (sigmaMatrix B) A_w ω - condSecondMoment μ (sigmaMatrix B) A ω) *ᵥ x :=
      ae_restrict_of_ae (h.mono fun ω hω ↦ by
        simpa only [star_trivial] using hω.dotProduct_mulVec_nonneg x)
    exact integral_nonneg_of_ae hae
  · intro h
    have hrat : ∀ q : Fin (p + 1) → ℚ, ∀ᵐ ω ∂μ,
        0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ (γ • condSecondMoment μ (sigmaMatrix B) A_w ω -
          condSecondMoment μ (sigmaMatrix B) A ω) *ᵥ (fun i ↦ (q i : ℝ)) := fun q ↦ by
      let x : Fin (p + 1) → ℝ := fun i ↦ (q i : ℝ)
      let g : Ω → ℝ := fun ω ↦ x ⬝ᵥ (γ • condSecondMoment μ (sigmaMatrix B) A_w ω -
        condSecondMoment μ (sigmaMatrix B) A ω) *ᵥ x
      have hg_meas : Measurable[sigmaMatrix B] g := by
        simp only [g, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul <|
          Finset.measurable_sum _ fun j _ ↦
            (((stronglyMeasurable_condExp (m := sigmaMatrix B)).measurable.const_mul γ).sub
              (stronglyMeasurable_condExp (m := sigmaMatrix B)).measurable).mul measurable_const
      have hbad : ∀ l : Fin m, μ {ω | B ω = B_vals l} ≠ 0 →
          ∀ ω ∈ {ω | B ω = B_vals l}, 0 ≤ g ω := fun l hl ω hω ↦ by
        have hint_nn : 0 ≤ ∫ ω' in {ω' | B ω' = B_vals l}, g ω' ∂μ := by
          rw [← hset_quad l x]; simpa only [star_trivial] using (h l).dotProduct_mulVec_nonneg x
        have hconst : ∫ ω' in {ω' | B ω' = B_vals l}, g ω' ∂μ =
            μ.real {ω' | B ω' = B_vals l} * g ω := by
          have hcongr : Set.EqOn g (fun _ ↦ g ω) {ω' | B ω' = B_vals l} := fun ω' hω' ↦
            measurable_const_on_fiber hg_meas (hω'.trans hω.symm)
          rw [setIntegral_congr_fun (hmB _ (hE_meas l)) hcongr, setIntegral_const, smul_eq_mul]
        rw [hconst] at hint_nn
        exact nonneg_of_mul_nonneg_right hint_nn (ENNReal.toReal_pos hl (measure_ne_top μ _))
      refine ae_iff.mpr <| measure_mono_null
        (t := ⋃ l ∈ {l : Fin m | μ {ω | B ω = B_vals l} = 0}, {ω | B ω = B_vals l})
        (fun ω hω ↦ ?_) ((measure_biUnion_null_iff (Set.to_countable _)).mpr fun l hl ↦ hl)
      obtain ⟨l, hl⟩ := hvals ω
      exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr
        ⟨by_contra fun hne ↦ hω (hbad l hne ω hl), hl⟩⟩
    filter_upwards [ae_all_iff.mpr hrat] with ω hω
    exact posSemidef_of_rat_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      (((isSymm_condSecondMoment μ (sigmaMatrix B) A_w ω).smul γ).sub
        (isSymm_condSecondMoment μ (sigmaMatrix B) A ω))) hω

private lemma condSecondMoment_ae_eq_of_indep [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {A : Ω → Fin (p + 1) → ℝ} (hAB : IndepFun A B μ)
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 μ) :
    condSecondMoment μ (sigmaMatrix B) A =ᵐ[μ] fun _ ↦ secondMoment μ A := by
  have hmA := aemeasurable_vec_of_memLp hA
  let A' := hmA.mk A
  have hAA' : A =ᵐ[μ] A' := hmA.ae_eq_mk
  have hm_indep : Indep (MeasurableSpace.comap A' inferInstance) (sigmaMatrix B) μ :=
    hAB.congr hAA' EventuallyEq.rfl
  have h_entry (i j : Fin (p + 1)) :
      μ[fun ω ↦ A ω i * A ω j | sigmaMatrix B] =ᵐ[μ] fun _ ↦ ∫ ω, A ω i * A ω j ∂μ := by
    have hsm : StronglyMeasurable[MeasurableSpace.comap A' inferInstance]
        (fun ω ↦ A' ω i * A' ω j) :=
      (((measurable_pi_apply i).comp (comap_measurable A')).mul
        ((measurable_pi_apply j).comp (comap_measurable A'))).stronglyMeasurable
    have hce := condExp_indep_eq hmA.measurable_mk.comap_le (sigmaMatrix_le hB) hsm hm_indep
    have hc1 : μ[fun ω ↦ A ω i * A ω j | sigmaMatrix B] =ᵐ[μ]
        μ[fun ω ↦ A' ω i * A' ω j | sigmaMatrix B] :=
      condExp_congr_ae (hAA'.mono fun ω hω ↦ by simp only; rw [hω])
    have hc2 : ∫ ω, A' ω i * A' ω j ∂μ = ∫ ω, A ω i * A ω j ∂μ :=
      integral_congr_ae (hAA'.symm.mono fun ω hω ↦ by simp only; rw [hω])
    filter_upwards [hc1, hce] with ω h1 h2; rw [h1, h2, hc2]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h_entry i j] with ω hω
  ext i j; exact hω i j

/-- **Proposition 1, part 3 (first claim)**: when $A$ and $A_w$ are each independent of $B$,
directional shift-space membership reduces to the unconditional Loewner inequality
$\mathbb{E}[A A^\top] \preceq \gamma \mathbb{E}[A_w A_w^\top]$. -/
theorem inShiftSpaceDir_indep_iff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {γ : ℝ} {A_w A : Ω → Fin (p + 1) → ℝ}
    (hAB : IndepFun A B μ) (hAwB : IndepFun A_w B μ)
    (hAw : ∀ i, MemLp (fun ω ↦ A_w ω i) 2 μ) (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 μ) :
    InShiftSpaceDir μ (sigmaMatrix B) γ A_w A ↔
      (γ • secondMoment μ A_w - secondMoment μ A).PosSemidef := by
  have h1 := condSecondMoment_ae_eq_of_indep hB hAwB hAw
  have h2 := condSecondMoment_ae_eq_of_indep hB hAB hA
  rw [inShiftSpaceDir_def]
  exact ⟨fun h ↦ Filter.eventually_const.mp (by
      filter_upwards [h, h1, h2] with ω hω h1ω h2ω; simpa [h1ω, h2ω] using hω),
    fun h ↦ by filter_upwards [h1, h2] with ω h1ω h2ω; simpa [h1ω, h2ω] using h⟩

/-- **Proposition 1, part 3 (family-independence form)**: when the entire family
$(A_1, \dots, A_k)$ is independent of $B$ and $A$ is independent of $B$, directional shift-space
membership along $A_w = \sum_{i=1}^k w_i A_i$ reduces to
$\mathbb{E}[A A^\top] \preceq \gamma \mathbb{E}[A_w A_w^\top]$. -/
theorem inShiftSpaceDir_indep_family_iff [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ}
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {γ : ℝ} {A_env : Fin k → Ω → Fin (p + 1) → ℝ} {A : Ω → Fin (p + 1) → ℝ} (w : Fin k → ℝ)
    (hAB : IndepFun A B μ) (hAenvB : IndepFun (fun ω i ↦ A_env i ω) B μ)
    (hAenv : ∀ i r, MemLp (fun ω ↦ A_env i ω r) 2 μ)
    (hA : ∀ r, MemLp (fun ω ↦ A ω r) 2 μ) :
    InShiftSpaceDir μ (sigmaMatrix B) γ (fun ω r ↦ ∑ i : Fin k, w i * A_env i ω r) A ↔
      (γ • secondMoment μ (fun ω r ↦ ∑ i : Fin k, w i * A_env i ω r) -
        secondMoment μ A).PosSemidef := by
  let ψ : (Fin k → Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) := fun M r ↦ ∑ i : Fin k, w i * M i r
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun r ↦
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply r).comp (measurable_pi_apply i))
  have hAwB : IndepFun (fun ω r ↦ ∑ i : Fin k, w i * A_env i ω r) B μ :=
    hAenvB.comp hψ measurable_id
  have hAw : ∀ r, MemLp (fun ω ↦ ∑ i : Fin k, w i * A_env i ω r) 2 μ := fun r ↦
    memLp_finsetSum _ fun i _ ↦ (hAenv i r).const_mul (w i)
  exact inShiftSpaceDir_indep_iff hB hAB hAwB hAw hA

/-- **Proposition 1, part 3 (repaired entrywise conditional expectation under independence)**:
when $(\varepsilon, A)$ is independent of $B$ and $\varepsilon$ is independent of $A$,
$\mathbb{E}[\varepsilon_r A_s \mid B] = \mathbb{E}[\varepsilon_r] \mathbb{E}[A_s]$ a.s. -/
theorem condExp_mul_of_indep [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε A : Ω → Fin (p + 1) → ℝ}
    (hεAB : IndepFun (fun ω ↦ (ε ω, A ω)) B μ) (hεA : IndepFun ε A μ)
    (hε : ∀ i, Integrable (fun ω ↦ ε ω i) μ) (hA : ∀ i, Integrable (fun ω ↦ A ω i) μ)
    (r s : Fin (p + 1)) :
    μ[fun ω ↦ ε ω r * A ω s | sigmaMatrix B] =ᵐ[μ]
      fun _ ↦ (∫ ω, ε ω r ∂μ) * (∫ ω, A ω s ∂μ) := by
  have hmε : AEMeasurable ε μ := aemeasurable_pi_iff.mpr fun i ↦ (hε i).aemeasurable
  have hmA : AEMeasurable A μ := aemeasurable_pi_iff.mpr fun i ↦ (hA i).aemeasurable
  let ε' := hmε.mk ε; let A' := hmA.mk A
  have hεeq : ε =ᵐ[μ] ε' := hmε.ae_eq_mk; have hAeq : A =ᵐ[μ] A' := hmA.ae_eq_mk
  have hεA'B : IndepFun (fun ω ↦ (ε' ω, A' ω)) B μ :=
    hεAB.congr (by filter_upwards [hεeq, hAeq] with ω h1 h2; rw [h1, h2]) EventuallyEq.rfl
  let φ : (Fin (p + 1) → ℝ) × (Fin (p + 1) → ℝ) → ℝ := fun z ↦ z.1 r * z.2 s
  have hφ : Measurable φ :=
    ((measurable_pi_apply r).comp measurable_fst).mul ((measurable_pi_apply s).comp measurable_snd)
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (ε' ω, A' ω)) inferInstance]
      (fun ω ↦ ε' ω r * A' ω s) :=
    (hφ.comp (comap_measurable fun ω ↦ (ε' ω, A' ω))).stronglyMeasurable
  have hce := condExp_indep_eq (hmε.measurable_mk.prodMk hmA.measurable_mk).comap_le
    (sigmaMatrix_le hB) hsm hεA'B
  have hint_prod : ∫ ω, ε' ω r * A' ω s ∂μ = (∫ ω, ε ω r ∂μ) * (∫ ω, A ω s ∂μ) := by
    rw [integral_congr_ae (by filter_upwards [hεeq, hAeq] with ω h1 h2; rw [← h1, ← h2])]
    simpa only [Function.comp_def, Pi.mul_apply] using
      (hεA.comp (measurable_pi_apply r) (measurable_pi_apply s)).integral_mul_eq_mul_integral
        (hε r).aestronglyMeasurable (hA s).aestronglyMeasurable
  have hc : μ[fun ω ↦ ε ω r * A ω s | sigmaMatrix B] =ᵐ[μ]
      μ[fun ω ↦ ε' ω r * A' ω s | sigmaMatrix B] :=
    condExp_congr_ae (by filter_upwards [hεeq, hAeq] with ω h1 h2; rw [h1, h2])
  filter_upwards [hc, hce] with ω h1 h2; rw [h1, h2, hint_prod]

/-- **Proposition 1, part 3 (repaired dot-product identity under independence)**: under the paper's
standing assumption $(\varepsilon, A) \perp B$ and $\varepsilon \perp A$,
$\mathbb{E}[\varepsilon \cdot A \mid B] = \mathbb{E}[\varepsilon] \cdot \mathbb{E}[A]$ a.s. -/
theorem condExp_dotProduct_of_indep [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε A : Ω → Fin (p + 1) → ℝ}
    (hεAB : IndepFun (fun ω ↦ (ε ω, A ω)) B μ) (hεA : IndepFun ε A μ)
    (hε : ∀ i, Integrable (fun ω ↦ ε ω i) μ) (hA : ∀ i, Integrable (fun ω ↦ A ω i) μ) :
    μ[fun ω ↦ ε ω ⬝ᵥ A ω | sigmaMatrix B] =ᵐ[μ]
      fun _ ↦ (fun i ↦ ∫ ω, ε ω i ∂μ) ⬝ᵥ (fun i ↦ ∫ ω, A ω i ∂μ) := by
  have hint (i : Fin (p + 1)) : Integrable (fun ω ↦ ε ω i * A ω i) μ :=
    (hεA.comp (measurable_pi_apply i) (measurable_pi_apply i)).integrable_mul (hε i) (hA i)
  have hsum : μ[fun ω ↦ ε ω ⬝ᵥ A ω | sigmaMatrix B] =ᵐ[μ]
      ∑ i : Fin (p + 1), μ[fun ω ↦ ε ω i * A ω i | sigmaMatrix B] := by
    convert condExp_finsetSum (μ := μ) (m := sigmaMatrix B) (s := Finset.univ)
      (fun i _ ↦ hint i) using 2
    ext ω; simp [dotProduct]
  filter_upwards [hsum, ae_all_iff.mpr fun i ↦ condExp_mul_of_indep hB hεAB hεA hε hA i i] with
    ω hω hterm
  rw [hω]; simp only [Finset.sum_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- **Proposition 1, part 3 (Williams §9.10 form)**: when $\varepsilon$ is $\sigma(B)$-measurable
and $A$ is independent of $B$, $\mathbb{E}[\varepsilon \cdot A \mid B] =
\varepsilon \cdot \mathbb{E}[A]$ a.s. -/
theorem condExp_dotProduct_of_measurable [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hB : Measurable B)
    {ε A : Ω → Fin (p + 1) → ℝ} (hε_meas : Measurable[sigmaMatrix B] ε)
    (hAB : IndepFun A B μ)
    (hε : ∀ i, Integrable (fun ω ↦ ε ω i) μ) (hA : ∀ i, Integrable (fun ω ↦ A ω i) μ) :
    μ[fun ω ↦ ε ω ⬝ᵥ A ω | sigmaMatrix B] =ᵐ[μ]
      fun ω ↦ ε ω ⬝ᵥ (fun i ↦ ∫ ω', A ω' i ∂μ) := by
  have hmA := aemeasurable_pi_iff.mpr fun i ↦ (hA i).aemeasurable
  let A' := hmA.mk A
  have hAeq : A =ᵐ[μ] A' := hmA.ae_eq_mk
  have hA'B : IndepFun A' B μ := hAB.congr hAeq EventuallyEq.rfl
  have hεA' : IndepFun ε A' μ := indep_of_indep_of_le_left hA'B.symm hε_meas.comap_le
  have hint (i : Fin (p + 1)) : Integrable (fun ω ↦ ε ω i * A ω i) μ :=
    ((hεA'.comp (measurable_pi_apply i) (measurable_pi_apply i)).integrable_mul (hε i)
      ((hA i).congr (hAeq.mono fun ω hω ↦ congrFun hω i))).congr
      (hAeq.mono fun ω hω ↦ by simp [congrFun hω i])
  have hsum : μ[fun ω ↦ ε ω ⬝ᵥ A ω | sigmaMatrix B] =ᵐ[μ]
      ∑ i : Fin (p + 1), μ[fun ω ↦ ε ω i * A ω i | sigmaMatrix B] := by
    convert condExp_finsetSum (μ := μ) (m := sigmaMatrix B) (s := Finset.univ)
      (fun i _ ↦ hint i) using 2
    ext ω; simp [dotProduct]
  have hterm (i : Fin (p + 1)) : μ[fun ω ↦ ε ω i * A ω i | sigmaMatrix B] =ᵐ[μ]
      fun ω ↦ ε ω i * ∫ ω', A ω' i ∂μ := by
    have hpull := condExp_mul_of_stronglyMeasurable_left
      ((measurable_pi_apply i).comp hε_meas).stronglyMeasurable (hint i) (hA i)
    change μ[fun ω ↦ ε ω i * A ω i | sigmaMatrix B] =ᵐ[μ]
      fun ω ↦ ε ω i * μ[fun ω ↦ A ω i | sigmaMatrix B] ω at hpull
    have hce_A' := condExp_indep_eq hmA.measurable_mk.comap_le (sigmaMatrix_le hB)
      ((measurable_pi_apply i).comp (comap_measurable A')).stronglyMeasurable hA'B
    have hce_A : μ[fun ω ↦ A ω i | sigmaMatrix B] =ᵐ[μ] fun _ ↦ ∫ ω', A ω' i ∂μ := by
      have hc1 : μ[fun ω ↦ A ω i | sigmaMatrix B] =ᵐ[μ]
          μ[fun ω ↦ A' ω i | sigmaMatrix B] :=
        condExp_congr_ae (hAeq.mono fun ω hω ↦ congrFun hω i)
      have hc2 : ∫ ω', A' ω' i ∂μ = ∫ ω', A ω' i ∂μ :=
        integral_congr_ae (hAeq.symm.mono fun ω hω ↦ congrFun hω i)
      filter_upwards [hc1, hce_A'] with ω h1 h2
      dsimp only [Function.comp_def] at h2; rw [h1, h2, hc2]
    filter_upwards [hpull, hce_A] with ω hp ha
    rw [hp, ha]
  filter_upwards [hsum, ae_all_iff.mpr hterm] with ω hω htermω
  rw [hω]; simp only [Finset.sum_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ htermω i

/-- Counterexample refuting the printed second claim of Proposition 1, part 3 (lines 319 and
327–334 of `arXiv:2307.15350v1`): on `Bool` with uniform probability measure, $p = 1$,
$B \equiv \frac{1}{2} I_2$ (so $B \neq 0$ and $I - B$ is invertible),
$\varepsilon(\mathrm{true}) = (1, 1)$, $\varepsilon(\mathrm{false}) = (-1, -1)$, and
$A \equiv (1, 1)$, all standing assumptions hold, yet $\mathbb{E}[A] \neq 0$,
$\varepsilon \neq 0$ everywhere, and $\varepsilon(\omega) \cdot \mathbb{E}[A] \neq 0$ everywhere. -/
theorem prop1_part3_counterexample :
    let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let B : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal fun _ ↦ (2⁻¹ : ℝ)
    let ε : Bool → Fin 2 → ℝ := fun b _ ↦ if b then 1 else -1
    let A : Bool → Fin 2 → ℝ := fun _ _ ↦ 1
    IsProbabilityMeasure μ ∧
      (∀ ω, B ω ≠ 0 ∧ IsUnit (1 - B ω).det) ∧
      IndepFun (fun ω ↦ (ε ω, A ω)) B μ ∧
      IndepFun ε A μ ∧
      (∀ r s : Fin 2, μ[fun ω ↦ ε ω r * A ω s | sigmaMatrix B] =ᵐ[μ] 0) ∧
      (μ[fun ω ↦ ε ω ⬝ᵥ A ω | sigmaMatrix B] =ᵐ[μ] 0) ∧
      ((fun i ↦ ∫ ω, A ω i ∂μ) ≠ 0) ∧
      (∀ ω, ε ω ≠ 0) ∧
      (∀ ω, ε ω ⬝ᵥ (fun i ↦ ∫ ω', A ω' i ∂μ) ≠ 0) := by
  intro μ B ε A
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hB_ok : ∀ ω, B ω ≠ 0 ∧ IsUnit (1 - B ω).det := fun _ ↦ by
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h00 := congrFun (congrFun h0 0) 0; norm_num [B] at h00
    · have hsub : 1 - B true = Matrix.diagonal fun _ : Fin 2 ↦ (2⁻¹ : ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
      change IsUnit (1 - B true).det
      rw [hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
      exact Ne.isUnit (by norm_num)
  have hint_bool (f : Bool → ℝ) : ∫ ω, f ω ∂μ = 2⁻¹ * f true + 2⁻¹ * f false := by
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    dsimp only [μ]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  have hmB : sigmaMatrix B = MeasurableSpace.comap
      (fun _ : Bool ↦ Matrix.diagonal fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) inferInstance := rfl
  have hmB_bot : sigmaMatrix B = ⊥ := by rw [hmB]; exact MeasurableSpace.comap_const _
  have hce_rs (r s : Fin 2) : μ[fun ω ↦ ε ω r * A ω s | sigmaMatrix B] =ᵐ[μ] 0 :=
    Eventually.of_forall fun ω ↦ by
      rw [hmB_bot, condExp_bot]; simp only [Pi.zero_apply]; rw [hint_bool]; simp [ε, A]
  have hce_dot : μ[fun ω ↦ ε ω ⬝ᵥ A ω | sigmaMatrix B] =ᵐ[μ] 0 :=
    Eventually.of_forall fun ω ↦ by
      rw [hmB_bot, condExp_bot]; simp only [Pi.zero_apply]; rw [hint_bool]
      simp [ε, A, dotProduct]
  have hEA (i : Fin 2) : (∫ ω', A ω' i ∂μ) = 1 := by rw [hint_bool]; simp [A]; norm_num
  refine ⟨hprob, hB_ok, indepFun_const_right _ _, indepFun_const_right ε (fun _ ↦ 1), hce_rs,
    hce_dot, ?_, ?_, ?_⟩
  · intro h0; have := congrFun h0 0; rw [hEA 0] at this; norm_num at this
  · intro ω h0; have := congrFun h0 0; cases ω <;> simp [ε] at this
  · intro ω; simp only [dotProduct, Fin.sum_univ_two, hEA, mul_one]; cases ω <;> norm_num [ε]

end ShiftSpace

end Papers.arxiv_2307_15350
