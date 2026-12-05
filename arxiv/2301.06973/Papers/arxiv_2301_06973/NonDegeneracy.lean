module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Angst, Dominique Malicet, Guillaume
   Poly, "Almost sure behavior of the critical points of random polynomials", arXiv:2301.06973v1,
   https://arxiv.org/abs/2301.06973v1, DOI: https://doi.org/10.1112/blms.12963. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Non-degenerate Random Vectors, Petrov's Estimate, and Complexification

This module formalizes the non-degeneracy theory, characteristic-function bound, and
complexification lemmas from Section 2.2 of Jürgen Angst, Dominique Malicet, and Guillaume Poly,
*Almost sure behavior of the critical points of random polynomials* (`arXiv:2301.06973`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06973».LinearDep`: almost sure linear dependence of a finite tuple of
  random variables `X : Fin d → Ω → 𝕜` with respect to a measure `P`.
* `Papers.«arxiv-2301.06973».IsNonDegenerate`: non-degeneracy of a finite tuple of `𝕜`-valued
  random variables (no nontrivial `𝕜`-linear combination is `P`-almost surely constant).
* `Papers.«arxiv-2301.06973».isNonDegenerate_iff_append_one`: equivalence between non-degeneracy
  of `(X₁, …, X_d)` and linear independence of `(X₁, …, X_d, 1)` under a probability measure.
* `Papers.«arxiv-2301.06973».IsNonDegenerateVec`,
  `Papers.«arxiv-2301.06973».IsNonDegenerateReal`: non-degeneracy for random vectors taking values
  in `EuclideanSpace 𝕜 (Fin d)` and `EuclideanSpace ℝ (Fin d)`, together with the inner-product
  characterization `Papers.«arxiv-2301.06973».isNonDegenerateReal_iff_inner`.
* `Papers.«arxiv-2301.06973».covarianceMatrix` and
  `Papers.«arxiv-2301.06973».isNonDegenerate_iff_posDef_covarianceMatrix`: covariance-matrix
  characterization of non-degeneracy for square-integrable real random vectors.
* `Papers.«arxiv-2301.06973».petrov_charFun_bound`: local quadratic upper bound
  `‖∫ ω, exp(i ⟨t, X(ω)⟩) dP‖ ≤ 1 - κ ‖t‖² ≤ exp(-(κ/2) ‖t‖²)` for a non-degenerate random
  vector in `ℝ^d` without any moment assumption.
* `Papers.«arxiv-2301.06973».linearDep_iff_measurePi_det_eq_zero`,
  `Papers.«arxiv-2301.06973».linearDep_complex_of_fin_real_comb`,
  `Papers.«arxiv-2301.06973».linearDep_complex_of_forall_real_comb`,
  `Papers.«arxiv-2301.06973».exists_real_comb_isNonDegenerateTuple`, and
  `Papers.«arxiv-2301.06973».exists_real_comb_isNonDegenerate`: determinant criterion on `P^d`,
  deduction of `ℂ`-linear dependence from `ℝ`-linear dependence of real combinations
  `a Re(X) + b Im(X)`, and existence of a unit-norm real projection of a non-degenerate complex
  random vector that remains non-degenerate over `ℝ`.
* `Papers.«arxiv-2301.06973».not_forall_real_comb_linearDep_of_linearDep_complex`: counterexample
  showing that the `(1) ⇒ (2)` implication in `\label{lem.complexification}` fails for `d = 2`.

## Source correspondence

* `main.tex`, `\label{def.degenere}`: `LinearDep`,
  `IsNonDegenerate`, `IsNonDegenerateVec`, `IsNonDegenerateReal`, `isNonDegenerate_iff_append_one`,
  `isNonDegenerateReal_iff_inner`.
* `main.tex`, Remark 2.1 (Section 2.2): `covarianceMatrix`,
  `variance_sum_mul_eq_quadratic`, `isNonDegenerate_iff_posDef_covarianceMatrix`.
* `main.tex`, `\label{lem.petrov}`: `petrov_charFun_bound`.
* `main.tex`, `\label{lem.complexification}`:
  `linearDep_iff_measurePi_det_eq_zero`, `linearDep_complex_of_fin_real_comb`,
  `linearDep_complex_of_forall_real_comb`, `exists_real_comb_isNonDegenerateTuple`,
  `exists_real_comb_isNonDegenerate`, `not_forall_real_comb_linearDep_of_linearDep_complex`.

## Formalization notes

* Statement discrepancy in Lemma 2.2 (`main.tex`, lines 252–263): the converse implication
  `(2) ⇒ (1)` (every real combination `a Re(X) + b Im(X)` is `ℝ`-linearly dependent implies `X` is
  `ℂ`-linearly dependent), which is the only direction used in Proposition 2.1, holds
  unconditionally (`linearDep_complex_of_forall_real_comb`, yielding
  `exists_real_comb_isNonDegenerate`). The forward implication `(1) ⇒ (2)` fails for `d ≥ 2`: on a
  two-point uniform probability space with `Z` taking values `1` and `i` each with probability
  `1/2`, the random vector `X = (Z, i Z)` satisfies `i X_0 - X_1 = 0` and is therefore `ℂ`-linearly
  dependent, whereas at `(a, b) = (1, 0)` its real part `Re(X) = (Re Z, -Im Z)` takes values
  `(1, 0)` and `(0, -1)` each with probability `1/2` and is `ℝ`-linearly independent
  (`not_forall_real_comb_linearDep_of_linearDep_complex`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped ENNReal RealInnerProductSpace ComplexConjugate

namespace Papers.arxiv_2301_06973

/-! ### Non-degenerate random vectors and linear dependence -/

section Defs

/-- A finite tuple of random variables `X : Fin d → Ω → 𝕜` is `P`-linearly dependent over `𝕜` if
some nonzero coefficient tuple `α : Fin d → 𝕜` satisfies `∑ i, α i * X i ω = 0` for `P`-almost
every `ω`. -/
def LinearDep {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Semiring 𝕜] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → 𝕜) : Prop :=
  ∃ α : Fin d → 𝕜, α ≠ 0 ∧ (fun ω ↦ ∑ i, α i * X i ω) =ᵐ[P] 0

lemma linearDep_def {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Semiring 𝕜] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → 𝕜) :
    LinearDep P X = (∃ α : Fin d → 𝕜, α ≠ 0 ∧ (fun ω ↦ ∑ i, α i * X i ω) =ᵐ[P] 0) := by
  rfl

@[simp, grind =]
lemma linearDep_iff {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Semiring 𝕜] {P : Measure Ω} {d : ℕ}
    {X : Fin d → Ω → 𝕜} :
    LinearDep P X ↔ ∃ α : Fin d → 𝕜, α ≠ 0 ∧ ∀ᵐ ω ∂P, ∑ i, α i * X i ω = 0 := by
  rfl

lemma not_linearDep_zero {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Semiring 𝕜] (P : Measure Ω)
    (X : Fin 0 → Ω → 𝕜) : ¬ LinearDep P X := by
  rintro ⟨α, hα, -⟩
  exact hα (Subsingleton.elim _ _)

lemma linearDep_congr {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Semiring 𝕜] {P : Measure Ω} {d : ℕ}
    {X Y : Fin d → Ω → 𝕜} (hXY : ∀ i, X i =ᵐ[P] Y i) :
    LinearDep P X ↔ LinearDep P Y := by
  have hall : ∀ᵐ ω ∂P, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
  refine ⟨fun ⟨α, hα, h0⟩ ↦ ⟨α, hα, ?_⟩, fun ⟨α, hα, h0⟩ ↦ ⟨α, hα, ?_⟩⟩
  · filter_upwards [h0, hall] with ω hω hXYω
    simpa [hXYω] using hω
  · filter_upwards [h0, hall] with ω hω hXYω
    simpa [← hXYω] using hω

/-- A tuple of `𝕜`-valued random variables `X : Fin d → Ω → 𝕜` is non-degenerate with respect to
`P` if no nonzero linear combination `∑ i, α i * X i` is `P`-almost surely constant. -/
def IsNonDegenerate {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Field 𝕜] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → 𝕜) : Prop :=
  ∀ (α : Fin d → 𝕜) (c : 𝕜), α ≠ 0 → ¬ ((fun ω ↦ ∑ i, α i * X i ω) =ᵐ[P] fun _ ↦ c)

lemma isNonDegenerate_def {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Field 𝕜] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → 𝕜) :
    IsNonDegenerate P X =
      (∀ (α : Fin d → 𝕜) (c : 𝕜), α ≠ 0 → ¬ ((fun ω ↦ ∑ i, α i * X i ω) =ᵐ[P] fun _ ↦ c)) := by
  rfl

lemma isNonDegenerate_iff {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Field 𝕜] {P : Measure Ω} {d : ℕ}
    {X : Fin d → Ω → 𝕜} :
    IsNonDegenerate P X ↔
      ∀ (α : Fin d → 𝕜) (c : 𝕜), α ≠ 0 → ¬ (∀ᵐ ω ∂P, ∑ i, α i * X i ω = c) := by
  rfl

@[simp]
lemma isNonDegenerate_zero {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Field 𝕜] (P : Measure Ω)
    (X : Fin 0 → Ω → 𝕜) : IsNonDegenerate P X := by
  intro α _ hα
  exact (hα (Subsingleton.elim _ _)).elim

/-- Under a probability measure `P`, `(X₁, …, X_d)` is non-degenerate if and only if the augmented
tuple `(X₁, …, X_d, 1)` is `P`-linearly independent over `𝕜`. -/
theorem isNonDegenerate_iff_append_one {Ω 𝕜 : Type*} [MeasurableSpace Ω] [Field 𝕜]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (X : Fin d → Ω → 𝕜) :
    IsNonDegenerate P X ↔ ¬ LinearDep P (@Fin.snoc d (fun _ ↦ Ω → 𝕜) X (fun _ ↦ 1)) := by
  let X1 : Fin (d + 1) → Ω → 𝕜 := @Fin.snoc d (fun _ ↦ Ω → 𝕜) X (fun _ ↦ 1)
  change IsNonDegenerate P X ↔ ¬ LinearDep P X1
  constructor
  · intro hnd ⟨β, hβ, hsum⟩
    let α : Fin d → 𝕜 := fun i ↦ β i.castSucc
    by_cases hα : α = 0
    · have hlast : β (Fin.last d) ≠ 0 := by
        intro hlast
        apply hβ
        ext j
        refine Fin.lastCases ?_ ?_ j
        · exact hlast
        · intro i
          exact congr_fun hα i
      have hconst : ∀ᵐ ω ∂P, β (Fin.last d) = 0 := by
        filter_upwards [hsum] with ω hω
        have h1 : (∑ j : Fin (d + 1), β j * X1 j ω) = 0 := hω
        rw [Fin.sum_univ_castSucc] at h1
        have hlast_eq : X1 (Fin.last d) ω = 1 := by simp [X1]
        have hinit : (∑ i : Fin d, β i.castSucc * X1 i.castSucc ω) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hαi : β i.castSucc = 0 := congr_fun hα i
            rw [hαi, zero_mul]
        rw [hinit, zero_add, hlast_eq, mul_one] at h1
        exact h1
      obtain ⟨ω, hω⟩ := hconst.exists
      exact hlast hω
    · refine hnd α (-β (Fin.last d)) hα ?_
      filter_upwards [hsum] with ω hω
      have h1 : (∑ j : Fin (d + 1), β j * X1 j ω) = 0 := hω
      rw [Fin.sum_univ_castSucc] at h1
      have h2 : (∑ i : Fin d, α i * X i ω) + β (Fin.last d) = 0 := by
        simpa [α, X1, Fin.snoc_castSucc, Fin.snoc_last] using h1
      exact eq_neg_of_add_eq_zero_left h2
  · intro hlin α c hα hconst
    apply hlin
    let β : Fin (d + 1) → 𝕜 := @Fin.snoc d (fun _ ↦ 𝕜) α (-c)
    refine ⟨β, ?_, ?_⟩
    · intro h0
      apply hα
      ext i
      simpa [β, Fin.snoc_castSucc] using congr_fun h0 i.castSucc
    · filter_upwards [hconst] with ω hω
      change (∑ j : Fin (d + 1), β j * X1 j ω) = 0
      rw [Fin.sum_univ_castSucc]
      simp [β, X1, Fin.snoc_castSucc, Fin.snoc_last, hω]

/-- Non-degeneracy of a random vector taking values in `EuclideanSpace 𝕜 (Fin d)`, defined via its
coordinate functions. -/
def IsNonDegenerateVec {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] (P : Measure Ω) {d : ℕ}
    (X : Ω → EuclideanSpace 𝕜 (Fin d)) : Prop :=
  IsNonDegenerate P (fun i ω ↦ X ω i)

lemma isNonDegenerateVec_def {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] (P : Measure Ω) {d : ℕ}
    (X : Ω → EuclideanSpace 𝕜 (Fin d)) :
    IsNonDegenerateVec P X = IsNonDegenerate P (fun i ω ↦ X ω i) := by
  rfl

@[simp, grind =]
lemma isNonDegenerateVec_iff {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace 𝕜 (Fin d)} :
    IsNonDegenerateVec P X ↔ IsNonDegenerate P (fun i ω ↦ X ω i) := by
  rfl

/-- Non-degeneracy of a random vector taking values in `EuclideanSpace ℝ (Fin d)`. -/
abbrev IsNonDegenerateReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsNonDegenerateVec P X

/-- Inner-product characterization of non-degeneracy for `ℝ^d`-valued random vectors. -/
theorem isNonDegenerateReal_iff_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateReal P X ↔
      ∀ (t : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        t ≠ 0 → ¬ ((fun ω ↦ ⟪t, X ω⟫) =ᵐ[P] fun _ ↦ c) := by
  change IsNonDegenerate P (fun i ω ↦ X ω i) ↔ _
  rw [isNonDegenerate_def]
  constructor
  · intro h t c ht hconst
    refine h (fun i ↦ t i) c ?_ ?_
    · intro h0
      apply ht
      ext i
      exact congr_fun h0 i
    · filter_upwards [hconst] with ω hω
      simpa [PiLp.inner_apply, mul_comm] using hω
  · intro h α c hα hconst
    let t : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 α
    have ht : t ≠ 0 := by
      intro h0
      apply hα
      ext i
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h0
    refine h t c ht ?_
    filter_upwards [hconst] with ω hω
    simpa [t, PiLp.inner_apply, mul_comm] using hω

end Defs

/-! ### Covariance matrix characterization -/

section Covariance

/-- The `d × d` covariance matrix of a tuple of real random variables `X : Fin d → Ω → ℝ` under
`P`, with `(i, j)`-entry `cov[X i, X j; P]`. -/
noncomputable def covarianceMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.covariance (X i) (X j) P

lemma covarianceMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) :
    covarianceMatrix P X = Matrix.of fun i j ↦ ProbabilityTheory.covariance (X i) (X j) P := by
  rfl

@[simp, grind =]
lemma covarianceMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) (i j : Fin d) :
    covarianceMatrix P X i j = ProbabilityTheory.covariance (X i) (X j) P := by
  rfl

lemma isHermitian_covarianceMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) : (covarianceMatrix P X).IsHermitian := by
  ext i j
  simp [covariance_comm]

/-- For a square-integrable real random vector `X`, the variance of `∑ i, α i * X i` equals the
quadratic form `α ⬝ᵥ (covarianceMatrix P X *ᵥ α)`. -/
theorem variance_sum_mul_eq_quadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ} (hL2 : ∀ i, MemLp (X i) 2 P)
    (α : Fin d → ℝ) :
    Var[fun ω ↦ ∑ i, α i * X i ω; P] = α ⬝ᵥ (covarianceMatrix P X *ᵥ α) := by
  have hαX : ∀ i, MemLp (fun ω ↦ α i * X i ω) 2 P := fun i ↦ (hL2 i).const_mul (α i)
  rw [variance_fun_sum hαX]
  simp only [dotProduct, mulVec, covarianceMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- A square-integrable real random vector `X` on a probability space is non-degenerate if and only
if its covariance matrix is positive definite. -/
theorem isNonDegenerate_iff_posDef_covarianceMatrix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ}
    (hL2 : ∀ i, MemLp (X i) 2 P) :
    IsNonDegenerate P X ↔ (covarianceMatrix P X).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · intro hnd
    refine ⟨isHermitian_covarianceMatrix P X, fun α hα ↦ ?_⟩
    have hmem : MemLp (fun ω ↦ ∑ i, α i * X i ω) 2 P := by
      simpa using memLp_finsetSum Finset.univ (fun i _ ↦ (hL2 i).const_mul (α i))
    have hquad : star α ⬝ᵥ (covarianceMatrix P X *ᵥ α) = Var[fun ω ↦ ∑ i, α i * X i ω; P] := by
      simpa using (variance_sum_mul_eq_quadratic P hL2 α).symm
    rw [hquad]
    have hnonneg : 0 ≤ Var[fun ω ↦ ∑ i, α i * X i ω; P] := variance_nonneg _ P
    refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
    have hae := ae_eq_integral_of_variance_eq_zero hmem hzero.symm
    exact hnd α (P[fun ω ↦ ∑ i, α i * X i ω]) hα hae
  · rintro ⟨_, hpos⟩ α c hα hconst
    have hvar0 : Var[fun ω ↦ ∑ i, α i * X i ω; P] = 0 := by
      rw [variance_congr hconst, variance_eq_integral aemeasurable_const]
      simp
    have hquad := variance_sum_mul_eq_quadratic P hL2 α
    have hgt : 0 < α ⬝ᵥ (covarianceMatrix P X *ᵥ α) := by simpa using hpos hα
    linarith

end Covariance

/-! ### Petrov's characteristic-function bound -/

section Petrov

private lemma two_div_pi_le_sinc {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc u := by
  wlog hu0 : 0 ≤ u generalizing u
  · have hneg : |(-u)| ≤ Real.pi / 2 := by simpa using hu
    simpa [Real.sinc_neg] using this hneg (by linarith)
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · rw [Real.sinc_zero, div_le_one Real.pi_pos]
    linarith [Real.two_le_pi]
  · rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    exact Real.mul_le_sin hu0 (abs_le.mp hu).2

private lemma cos_le_one_sub_two_div_pi_sq_mul_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    Real.cos θ ≤ 1 - 2 / Real.pi ^ 2 * θ ^ 2 := by
  have hu : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hθ zero_le_two
  have hsinc := two_div_pi_le_sinc hu
  have hsin : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    rcases eq_or_ne θ 0 with rfl | hne
    · simp
    · have h2 : θ / 2 ≠ 0 := div_ne_zero hne two_ne_zero
      have hsinc' : 2 / Real.pi ≤ |Real.sin (θ / 2)| / |θ / 2| := by
        refine hsinc.trans ?_
        rw [Real.sinc_of_ne_zero h2, ← abs_div]
        exact le_abs_self _
      have habs_pos : 0 < |θ / 2| := abs_pos.mpr h2
      rw [le_div_iff₀ habs_pos] at hsinc'
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hsinc'
      have hmul_eq : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
      linarith
  have hsq : (|θ| / Real.pi) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [div_pow, sq_abs, sq_abs, Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ θ (two_ne_zero : (2 : ℝ) ≠ 0)] at hsq
  have hsq' : 2 / Real.pi ^ 2 * θ ^ 2 = 2 * (θ ^ 2 / Real.pi ^ 2) := by ring
  linarith

private lemma sq_norm_integral_cexp_eq_integral_cos {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : AEMeasurable f Q) :
    ‖∫ ω, Complex.exp ((f ω : ℂ) * Complex.I) ∂Q‖ ^ 2 =
      ∫ p : Ω × Ω, Real.cos (f p.1 - f p.2) ∂(Q.prod Q) := by
  set z : ℂ := ∫ ω, Complex.exp ((f ω : ℂ) * Complex.I) ∂Q
  have hconj : starRingEnd ℂ z = ∫ ω, Complex.exp ((-(f ω : ℂ)) * Complex.I) ∂Q := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all Q fun ω ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hprod :
      z * starRingEnd ℂ z =
        ∫ p : Ω × Ω, Complex.exp (((f p.1 - f p.2 : ℝ) : ℂ) * Complex.I) ∂(Q.prod Q) := by
    rw [hconj, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all (Q.prod Q) fun p ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.conj_mul']
    norm_cast
  rw [← hre, hprod]
  have hint :
      Integrable (fun p : Ω × Ω ↦ Complex.exp (((f p.1 - f p.2 : ℝ) : ℂ) * Complex.I))
        (Q.prod Q) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hf1 : AEMeasurable (fun p : Ω × Ω ↦ f p.1) (Q.prod Q) :=
        hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hf2 : AEMeasurable (fun p : Ω × Ω ↦ f p.2) (Q.prod Q) :=
        hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (Complex.continuous_exp.measurable.comp_aemeasurable
        (((Complex.continuous_ofReal.measurable.comp_aemeasurable (hf1.sub hf2)).mul_const
          Complex.I))).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
  have hre_int := Complex.reCLM.integral_comp_comm hint
  change (Complex.reCLM (∫ p : Ω × Ω,
    Complex.exp (((f p.1 - f p.2 : ℝ) : ℂ) * Complex.I) ∂(Q.prod Q))) = _
  rw [← hre_int]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [Complex.reCLM_apply]
  exact Complex.exp_ofReal_mul_I_re (f p.1 - f p.2)

private def constInnerSubmodule {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {α | ∃ c : ℝ, ∀ᵐ ω ∂(P.restrict {ω | ‖X ω‖ ≤ (n : ℝ)}), ⟪α, X ω⟫ = c}
  add_mem' := by
    rintro α β ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [hc₁, hc₂] with ω h₁ h₂
    rw [inner_add_left, h₁, h₂]
  zero_mem' := ⟨0, ae_of_all _ fun ω ↦ inner_zero_left (X ω)⟩
  smul_mem' := by
    rintro r α ⟨c, hc⟩
    refine ⟨r * c, ?_⟩
    filter_upwards [hc] with ω hω
    rw [real_inner_smul_left, hω]

private lemma constInnerSubmodule_anti {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) {m n : ℕ} (hmn : m ≤ n) :
    constInnerSubmodule P X n ≤ constInnerSubmodule P X m := by
  rintro α ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hsub : {ω | ‖X ω‖ ≤ (m : ℝ)} ⊆ {ω | ‖X ω‖ ≤ (n : ℝ)} := fun ω hω ↦
    le_trans (Set.mem_ofPred_eq.mp hω) (Nat.cast_le.mpr hmn)
  exact ae_mono (Measure.restrict_mono hsub le_rfl) hc

private lemma exists_bounded_truncation_nonDegenerate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : AEMeasurable X P) (hnd : IsNonDegenerateReal P X) :
    ∃ N : ℕ, P {ω | ‖X ω‖ ≤ (N : ℝ)} ≠ 0 ∧
      IsNonDegenerateReal ((P {ω | ‖X ω‖ ≤ (N : ℝ)})⁻¹ • P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)}) X := by
  have hunion : (⋃ n : ℕ, {ω : Ω | ‖X ω‖ ≤ (n : ℝ)}) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge ‖X ω‖
  have hpos_ex : ∃ n₀ : ℕ, P {ω | ‖X ω‖ ≤ (n₀ : ℝ)} ≠ 0 := by
    by_contra! hall
    have h0 : P Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hall
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨n₀, hn₀⟩ := hpos_ex
  let S : Set ℕ := Set.range fun k : ℕ ↦ Module.finrank ℝ (constInnerSubmodule P X (n₀ + k))
  have hS_ne : S.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hk_mem : sInf S ∈ S := Nat.sInf_mem hS_ne
  rcases hk_mem with ⟨k, hk⟩
  set N := n₀ + k
  have hPN : P {ω | ‖X ω‖ ≤ (N : ℝ)} ≠ 0 := by
    intro hzero
    apply hn₀
    refine le_antisymm ?_ zero_le
    calc
      P {ω | ‖X ω‖ ≤ (n₀ : ℝ)} ≤ P {ω | ‖X ω‖ ≤ (N : ℝ)} :=
        measure_mono fun ω hω ↦
          le_trans (Set.mem_ofPred_eq.mp hω) (Nat.cast_le.mpr (Nat.le_add_right n₀ k))
      _ = 0 := hzero
  have hWN_bot : constInnerSubmodule P X N = ⊥ := by
    rw [eq_bot_iff]
    intro α hαN
    by_contra hα0
    have hEq : ∀ m ≥ N, constInnerSubmodule P X m = constInnerSubmodule P X N := by
      intro m hm
      have hle : constInnerSubmodule P X m ≤ constInnerSubmodule P X N :=
        constInnerSubmodule_anti P X hm
      have hmemS : Module.finrank ℝ (constInnerSubmodule P X m) ∈ S := by
        refine ⟨m - n₀, ?_⟩
        have hm0 : n₀ ≤ m := le_trans (Nat.le_add_right n₀ k) hm
        dsimp only
        rw [Nat.add_sub_cancel' hm0]
      have hfr : Module.finrank ℝ (constInnerSubmodule P X N) ≤
          Module.finrank ℝ (constInnerSubmodule P X m) := by
        simpa [N, ← hk] using Nat.sInf_le hmemS
      exact Submodule.eq_of_le_of_finrank_le hle hfr
    rcases hαN with ⟨cN, hcN⟩
    have hall_m : ∀ m : ℕ, ∀ᵐ ω ∂(P.restrict {ω | ‖X ω‖ ≤ (m : ℝ)}), ⟪α, X ω⟫ = cN := by
      intro m
      rcases le_total m N with hmN | hNm
      · have hsub : {ω | ‖X ω‖ ≤ (m : ℝ)} ⊆ {ω | ‖X ω‖ ≤ (N : ℝ)} := fun ω hω ↦
          le_trans (Set.mem_ofPred_eq.mp hω) (Nat.cast_le.mpr hmN)
        exact ae_mono (Measure.restrict_mono hsub le_rfl) hcN
      · have hαm : α ∈ constInnerSubmodule P X m := by
          rw [hEq m hNm]
          exact ⟨cN, hcN⟩
        obtain ⟨cm, hcm⟩ := hαm
        have hsub : {ω | ‖X ω‖ ≤ (N : ℝ)} ⊆ {ω | ‖X ω‖ ≤ (m : ℝ)} := fun ω hω ↦
          le_trans (Set.mem_ofPred_eq.mp hω) (Nat.cast_le.mpr hNm)
        have hcm_on_N : ∀ᵐ ω ∂(P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)}), ⟪α, X ω⟫ = cm :=
          ae_mono (Measure.restrict_mono hsub le_rfl) hcm
        have hRN_ne : (P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)}) Set.univ ≠ 0 := by
          simpa [Measure.restrict_apply_univ] using hPN
        have : NeZero (P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)}) :=
          ⟨fun h ↦ hRN_ne (by simp [h])⟩
        have hboth : ∀ᵐ ω ∂(P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)}),
            ⟪α, X ω⟫ = cN ∧ ⟪α, X ω⟫ = cm := hcN.and hcm_on_N
        obtain ⟨ω₀, h1, h2⟩ := hboth.exists
        have hceq : cm = cN := h2.symm.trans h1
        simpa [hceq] using hcm
    have hae_P : ∀ᵐ ω ∂P, ⟪α, X ω⟫ = cN := by
      let Y := hXm.mk X
      have hXY : X =ᵐ[P] Y := hXm.ae_eq_mk
      have hall_Y : ∀ m : ℕ, ∀ᵐ ω ∂P, ‖Y ω‖ ≤ (m : ℝ) → ⟪α, Y ω⟫ = cN := by
        intro m
        have hm_meas : MeasurableSet {ω | ‖Y ω‖ ≤ (m : ℝ)} :=
          measurableSet_le hXm.measurable_mk.norm measurable_const
        have hXY_m : ∀ᵐ ω ∂P, (‖X ω‖ ≤ (m : ℝ) ↔ ‖Y ω‖ ≤ (m : ℝ)) := by
          filter_upwards [hXY] with ω hω using by simp [hω]
        have hc_Y : ∀ᵐ ω ∂(P.restrict {ω | ‖Y ω‖ ≤ (m : ℝ)}), ⟪α, Y ω⟫ = cN := by
          have hrest_eq : P.restrict {ω | ‖Y ω‖ ≤ (m : ℝ)} =
              P.restrict {ω | ‖X ω‖ ≤ (m : ℝ)} :=
            Measure.restrict_congr_set
              (Filter.eventuallyEqSet_iff.mpr (hXY_m.mono fun _ h ↦ h.symm))
          rw [hrest_eq]
          filter_upwards [hall_m m, ae_restrict_of_ae hXY] with ω h1 h2
          rwa [← h2]
        exact (ae_restrict_iff' hm_meas).mp hc_Y
      have hall_all : ∀ᵐ ω ∂P, ∀ m : ℕ, ‖Y ω‖ ≤ (m : ℝ) → ⟪α, Y ω⟫ = cN :=
        ae_all_iff.mpr hall_Y
      filter_upwards [hXY, hall_all] with ω hω hallω
      obtain ⟨m, hm⟩ := exists_nat_ge ‖Y ω‖
      rw [hω]
      exact hallω m hm
    exact (isNonDegenerateReal_iff_inner.mp hnd) α cN hα0 hae_P
  refine ⟨N, hPN, ?_⟩
  rw [isNonDegenerateReal_iff_inner]
  intro t c ht hconst
  have hc_inv : (P {ω | ‖X ω‖ ≤ (N : ℝ)})⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (measure_ne_top P _)
  have hconst_rest : ∀ᵐ ω ∂(P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)}), ⟪t, X ω⟫ = c :=
    (Measure.ae_ennreal_smul_measure_iff hc_inv).mp hconst
  have ht_mem : t ∈ constInnerSubmodule P X N := ⟨c, hconst_rest⟩
  rw [hWN_bot, Submodule.mem_bot] at ht_mem
  exact ht ht_mem

private lemma petrov_charFun_bound_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {d : ℕ} (hd : 0 < d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hXm : AEMeasurable X Q)
    (hnd : IsNonDegenerateReal Q X) {R : ℝ} (hR : 0 ≤ R) (hbdd : ∀ᵐ ω ∂Q, ‖X ω‖ ≤ R) :
    ∃ δ > 0, ∃ κ > 0, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ δ →
      ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂Q‖ ≤ 1 - κ * ‖t‖ ^ 2 := by
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    if ‖hXm.mk X ω‖ ≤ R then hXm.mk X ω else 0
  have hYm : Measurable Y := by
    refine Measurable.ite ?_ hXm.measurable_mk measurable_const
    exact measurableSet_le hXm.measurable_mk.norm measurable_const
  have hXY : X =ᵐ[Q] Y := by
    filter_upwards [hXm.ae_eq_mk, hbdd] with ω hmk hω
    have hmk_le : ‖hXm.mk X ω‖ ≤ R := by rwa [← hmk]
    simp [Y, hmk, hmk_le]
  have hY_le : ∀ ω, ‖Y ω‖ ≤ R := by
    intro ω
    dsimp only [Y]
    split_ifs with h
    · exact h
    · simpa using hR
  have hdiff_le : ∀ p : Ω × Ω, ‖Y p.1 - Y p.2‖ ≤ 2 * R := fun p ↦ by
    calc
      ‖Y p.1 - Y p.2‖ ≤ ‖Y p.1‖ + ‖Y p.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hY_le p.1) (hY_le p.2)
      _ = 2 * R := by ring
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t ↦ ∫ p : Ω × Ω, ⟪t, Y p.1 - Y p.2⟫ ^ 2 ∂(Q.prod Q)
  have hΦ_int : ∀ t, Integrable (fun p : Ω × Ω ↦ ⟪t, Y p.1 - Y p.2⟫ ^ 2) (Q.prod Q) := by
    intro t
    refine (integrable_const ((‖t‖ * (2 * R)) ^ 2)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hm : Measurable fun p : Ω × Ω ↦ ⟪t, Y p.1 - Y p.2⟫ ^ 2 :=
        ((continuous_const.inner continuous_id).measurable.comp
          ((hYm.comp measurable_fst).sub (hYm.comp measurable_snd))).pow_const 2
      exact hm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs : |⟪t, Y p.1 - Y p.2⟫| ≤ ‖t‖ * (2 * R) :=
        (abs_real_inner_le_norm t _).trans
          (mul_le_mul_of_nonneg_left (hdiff_le p) (norm_nonneg t))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs] at hsq
  have hΦ_cont : Continuous Φ := by
    have heq : Φ = fun t ↦ ∑ i : Fin d, ∑ j : Fin d,
        t i * t j *
          ∫ p : Ω × Ω, (Y p.1 i - Y p.2 i) * (Y p.1 j - Y p.2 j) ∂(Q.prod Q) := by
      ext t
      have hpw : ∀ p : Ω × Ω, ⟪t, Y p.1 - Y p.2⟫ ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d,
            t i * t j * ((Y p.1 i - Y p.2 i) * (Y p.1 j - Y p.2 j)) := by
        intro p
        rw [PiLp.inner_apply, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        ring
      have hij_int : ∀ i j : Fin d,
          Integrable (fun p : Ω × Ω ↦
            t i * t j * ((Y p.1 i - Y p.2 i) * (Y p.1 j - Y p.2 j))) (Q.prod Q) := by
        intro i j
        refine ((integrable_const ((2 * R) * (2 * R))).mono' ?_ (ae_of_all _ fun p ↦ ?_)).const_mul
          (t i * t j)
        · have hmi : Measurable fun p : Ω × Ω ↦ Y p.1 i - Y p.2 i :=
            ((PiLp.continuous_apply 2 _ i).measurable.comp (hYm.comp measurable_fst)).sub
              ((PiLp.continuous_apply 2 _ i).measurable.comp (hYm.comp measurable_snd))
          have hmj : Measurable fun p : Ω × Ω ↦ Y p.1 j - Y p.2 j :=
            ((PiLp.continuous_apply 2 _ j).measurable.comp (hYm.comp measurable_fst)).sub
              ((PiLp.continuous_apply 2 _ j).measurable.comp (hYm.comp measurable_snd))
          exact (hmi.mul hmj).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          have hi : |Y p.1 i - Y p.2 i| ≤ 2 * R :=
            (PiLp.norm_apply_le (Y p.1 - Y p.2) i).trans (hdiff_le p)
          have hj : |Y p.1 j - Y p.2 j| ≤ 2 * R :=
            (PiLp.norm_apply_le (Y p.1 - Y p.2) j).trans (hdiff_le p)
          exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
      simp only [Φ, hpw]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hij_int i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hij_int i j]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [heq]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).mul continuous_const
  have hΦ_pos : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → 0 < Φ u := by
    intro u hu
    have hnonneg : 0 ≤ Φ u := integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
    have hae_zero : ∀ᵐ p : Ω × Ω ∂(Q.prod Q), ⟪u, Y p.1 - Y p.2⟫ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hΦ_int u)).mp h0.symm
    have hmeas_set : MeasurableSet {p : Ω × Ω | ⟪u, Y p.1 - Y p.2⟫ = 0} :=
      measurableSet_eq_fun
        ((continuous_const.inner continuous_id).measurable.comp
          ((hYm.comp measurable_fst).sub (hYm.comp measurable_snd)))
        measurable_const
    have hae_prod : ∀ᵐ p : Ω × Ω ∂(Q.prod Q), ⟪u, Y p.1 - Y p.2⟫ = 0 := by
      filter_upwards [hae_zero] with p hp using sq_eq_zero_iff.mp hp
    have hae_ae : ∀ᵐ ω₁ ∂Q, ∀ᵐ ω₂ ∂Q, ⟪u, Y ω₁ - Y ω₂⟫ = 0 :=
      (Measure.ae_prod_iff_ae_ae hmeas_set).mp hae_prod
    obtain ⟨ω₁, hω₁⟩ := hae_ae.exists
    have hconst_X : ∀ᵐ ω₂ ∂Q, ⟪u, X ω₂⟫ = ⟪u, Y ω₁⟫ := by
      filter_upwards [hω₁, hXY] with ω₂ h12 hXY2
      rw [hXY2]
      rw [inner_sub_right, sub_eq_zero] at h12
      exact h12.symm
    exact (isNonDegenerateReal_iff_inner.mp hnd) u ⟪u, Y ω₁⟫ hu hconst_X
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    simp
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hsphere_ne
      hΦ_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    simp [h] at hu₀_norm
  set c₀ : ℝ := Φ u₀
  have hc₀_pos : 0 < c₀ := hΦ_pos u₀ hu₀_ne
  have hΦ_ge : ∀ t : EuclideanSpace ℝ (Fin d), c₀ * ‖t‖ ^ 2 ≤ Φ t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Φ]
    · have htnorm : 0 < ‖t‖ := norm_pos_iff.mpr ht
      let u : EuclideanSpace ℝ (Fin d) := ‖t‖⁻¹ • t
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ htnorm.ne']
      have hc_le : c₀ ≤ Φ u := hu₀_min hu_mem
      have hΦ_smul : Φ t = ‖t‖ ^ 2 * Φ u := by
        have ht_eq : t = ‖t‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ htnorm.ne']
        conv_lhs => rw [ht_eq]
        dsimp only [Φ]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only
        rw [real_inner_smul_left]
        ring
      rw [hΦ_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left hc_le (sq_nonneg _)
  let δ : ℝ := min (Real.pi / (2 * R + 1)) (Real.pi / Real.sqrt (2 * c₀))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos Real.pi_pos (by positivity))
      (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨δ, hδ_pos, c₀ / Real.pi ^ 2, div_pos hc₀_pos (sq_pos_of_pos Real.pi_pos), ?_⟩
  intro t ht
  have ht1 : ‖t‖ ≤ Real.pi / (2 * R + 1) := ht.trans (min_le_left _ _)
  have ht2 : ‖t‖ ≤ Real.pi / Real.sqrt (2 * c₀) := ht.trans (min_le_right _ _)
  have hint_eq :
      ∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂Q =
        ∫ ω, Complex.exp ((⟪t, Y ω⟫ : ℂ) * Complex.I) ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [hXY] with ω hω using by simp [hω]
  rw [hint_eq]
  have hsq_eq := sq_norm_integral_cexp_eq_integral_cos Q (f := fun ω ↦ ⟪t, Y ω⟫)
    ((continuous_const.inner continuous_id).measurable.comp hYm).aemeasurable
  have hcos_int : Integrable (fun p : Ω × Ω ↦ Real.cos (⟪t, Y p.1⟫ - ⟪t, Y p.2⟫)) (Q.prod Q) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hm : Measurable fun p : Ω × Ω ↦ Real.cos (⟪t, Y p.1⟫ - ⟪t, Y p.2⟫) :=
        Real.continuous_cos.measurable.comp
          (((continuous_const.inner continuous_id).measurable.comp (hYm.comp measurable_fst)).sub
            ((continuous_const.inner continuous_id).measurable.comp (hYm.comp measurable_snd)))
      exact hm.aestronglyMeasurable
    · simp [Real.abs_cos_le_one]
  have htheta_le : ∀ p : Ω × Ω, |⟪t, Y p.1 - Y p.2⟫| ≤ Real.pi := by
    intro p
    calc
      |⟪t, Y p.1 - Y p.2⟫| ≤ ‖t‖ * ‖Y p.1 - Y p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖t‖ * (2 * R) := mul_le_mul_of_nonneg_left (hdiff_le p) (norm_nonneg t)
      _ ≤ ‖t‖ * (2 * R + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
      _ ≤ Real.pi := (le_div_iff₀ (by positivity : 0 < 2 * R + 1)).mp ht1
  have hcos_bound :
      ∫ p : Ω × Ω, Real.cos (⟪t, Y p.1⟫ - ⟪t, Y p.2⟫) ∂(Q.prod Q) ≤
        1 - 2 / Real.pi ^ 2 * Φ t := by
    have hrhs_int :
        Integrable (fun p : Ω × Ω ↦ 1 - 2 / Real.pi ^ 2 * ⟪t, Y p.1 - Y p.2⟫ ^ 2)
          (Q.prod Q) :=
      (integrable_const 1).sub ((hΦ_int t).const_mul _)
    calc
      ∫ p : Ω × Ω, Real.cos (⟪t, Y p.1⟫ - ⟪t, Y p.2⟫) ∂(Q.prod Q)
        ≤ ∫ p : Ω × Ω, (1 - 2 / Real.pi ^ 2 * ⟪t, Y p.1 - Y p.2⟫ ^ 2) ∂(Q.prod Q) := by
          refine integral_mono_ae hcos_int hrhs_int (ae_of_all _ fun p ↦ ?_)
          dsimp only
          rw [← inner_sub_right]
          exact cos_le_one_sub_two_div_pi_sq_mul_sq (htheta_le p)
      _ = (∫ _ : Ω × Ω, (1 : ℝ) ∂(Q.prod Q)) -
            2 / Real.pi ^ 2 * Φ t := by
          rw [integral_sub (integrable_const 1) ((hΦ_int t).const_mul _), integral_const_mul]
      _ = 1 - 2 / Real.pi ^ 2 * Φ t := by simp
  set a : ℝ := 2 * c₀ / Real.pi ^ 2 * ‖t‖ ^ 2
  have ha_le_one : a ≤ 1 := by
    have h1 : ‖t‖ * Real.sqrt (2 * c₀) ≤ Real.pi :=
      (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp ht2
    have h2 : (‖t‖ * Real.sqrt (2 * c₀)) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    dsimp only [a]
    rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos Real.pi_pos)]
    linarith
  have hsq_le : ‖∫ ω, Complex.exp ((⟪t, Y ω⟫ : ℂ) * Complex.I) ∂Q‖ ^ 2 ≤ 1 - a := by
    rw [hsq_eq]
    refine hcos_bound.trans ?_
    have hmul : 2 / Real.pi ^ 2 * (c₀ * ‖t‖ ^ 2) ≤ 2 / Real.pi ^ 2 * Φ t :=
      mul_le_mul_of_nonneg_left (hΦ_ge t) (by positivity)
    have ha_eq : 2 / Real.pi ^ 2 * (c₀ * ‖t‖ ^ 2) = a := by ring
    linarith
  set x : ℝ := ‖∫ ω, Complex.exp ((⟪t, Y ω⟫ : ℂ) * Complex.I) ∂Q‖
  have hx_nonneg : 0 ≤ x := norm_nonneg _
  have h1a_nonneg : 0 ≤ 1 - a / 2 := by linarith
  have hx_sq : x ^ 2 ≤ (1 - a / 2) ^ 2 := by
    calc
      x ^ 2 ≤ 1 - a := hsq_le
      _ ≤ 1 - a + (a / 2) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (1 - a / 2) ^ 2 := by ring
  have hx_le : x ≤ 1 - a / 2 := by
    have habs := sq_le_sq.mp hx_sq
    rwa [abs_of_nonneg hx_nonneg, abs_of_nonneg h1a_nonneg] at habs
  have ha_half : 1 - a / 2 = 1 - c₀ / Real.pi ^ 2 * ‖t‖ ^ 2 := by
    dsimp only [a]
    ring
  rwa [ha_half] at hx_le

/-- Petrov-type local quadratic upper bound on the characteristic function of a non-degenerate
`ℝ^d`-valued random vector, without any integrability or moment assumption. -/
theorem petrov_charFun_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : AEMeasurable X P) (hnd : IsNonDegenerateReal P X) :
    ∃ δ > 0, ∃ κ > 0, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ δ →
      ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖ ≤ 1 - κ * ‖t‖ ^ 2 ∧
        1 - κ * ‖t‖ ^ 2 ≤ Real.exp (-(κ / 2) * ‖t‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t _ ↦ ?_⟩
    have ht0 : t = 0 := Subsingleton.elim _ _
    subst ht0
    simp
  · obtain ⟨N, hPN_raw, hnd_raw⟩ := exists_bounded_truncation_nonDegenerate P hXm hnd
    let Xm := hXm.mk X
    have hXXm : X =ᵐ[P] Xm := hXm.ae_eq_mk
    let S : Set Ω := {ω | ‖Xm ω‖ ≤ (N : ℝ)}
    have hS_meas : MeasurableSet S := measurableSet_le hXm.measurable_mk.norm measurable_const
    have hS_ae : ({ω | ‖X ω‖ ≤ (N : ℝ)} : Set Ω) =ᵐ[P] S := by
      filter_upwards [hXXm] with ω hω
      simp [S, hω]
    have hPS_eq : P {ω | ‖X ω‖ ≤ (N : ℝ)} = P S := measure_congr hS_ae
    have hPS_ne : P S ≠ 0 := hPS_eq ▸ hPN_raw
    have hrest_eq : P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)} = P.restrict S :=
      Measure.restrict_congr_set hS_ae
    let Q : Measure Ω := (P S)⁻¹ • P.restrict S
    have hQ_eq : Q = (P {ω | ‖X ω‖ ≤ (N : ℝ)})⁻¹ • P.restrict {ω | ‖X ω‖ ≤ (N : ℝ)} := by
      simp [Q, hPS_eq, hrest_eq]
    have hPS_lt_top : P S ≠ ∞ := measure_ne_top P S
    have : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      simp [Q, ENNReal.inv_mul_cancel hPS_ne hPS_lt_top]
    have hndQ : IsNonDegenerateReal Q Xm := by
      have hndQ_X : IsNonDegenerateReal Q X := hQ_eq ▸ hnd_raw
      rw [isNonDegenerateReal_iff_inner] at hndQ_X ⊢
      intro t c ht hconst
      refine hndQ_X t c ht ?_
      have hXXm_Q : X =ᵐ[Q] Xm := Measure.ae_smul_measure (ae_restrict_of_ae hXXm) _
      filter_upwards [hconst, hXXm_Q] with ω h1 h2
      rwa [h2]
    have hbddQ : ∀ᵐ ω ∂Q, ‖Xm ω‖ ≤ (N : ℝ) :=
      Measure.ae_smul_measure (ae_restrict_mem hS_meas) _
    obtain ⟨δ, hδ, κQ, hκQ, hboundQ⟩ :=
      petrov_charFun_bound_of_bounded Q hd hXm.measurable_mk.aemeasurable hndQ
        (Nat.cast_nonneg N) hbddQ
    set cS : ℝ := (P S).toReal
    have hcS_pos : 0 < cS := ENNReal.toReal_pos hPS_ne hPS_lt_top
    refine ⟨δ, hδ, cS * κQ, mul_pos hcS_pos hκQ, fun t ht ↦ ?_⟩
    have hfirst : ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖ ≤
        1 - cS * κQ * ‖t‖ ^ 2 := by
      let f : Ω → ℂ := fun ω ↦ Complex.exp ((⟪t, Xm ω⟫ : ℂ) * Complex.I)
      have hf_eq : (∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P) = ∫ ω, f ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hXXm] with ω hω using by simp [f, hω]
      have hf_int : Integrable f P := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
        · exact (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              ((continuous_const.inner continuous_id).measurable.comp hXm.measurable_mk)).mul_const
              Complex.I)).aestronglyMeasurable
        · simp [f]
      rw [hf_eq, ← integral_add_compl hS_meas hf_int]
      have hQ_int : ∫ ω, f ω ∂Q = cS⁻¹ • ∫ ω in S, f ω ∂P := by
        simp [Q, cS, integral_smul_measure, ENNReal.toReal_inv]
      have hS_int : ∫ ω in S, f ω ∂P = cS • ∫ ω, f ω ∂Q := by
        rw [hQ_int, smul_smul, mul_inv_cancel₀ hcS_pos.ne', one_smul]
      have hcompl_norm : ‖∫ ω in Sᶜ, f ω ∂P‖ ≤ (P Sᶜ).toReal := by
        calc
          ‖∫ ω in Sᶜ, f ω ∂P‖ ≤ ∫ ω in Sᶜ, ‖f ω‖ ∂P := norm_integral_le_integral_norm f
          _ = ∫ _ in Sᶜ, (1 : ℝ) ∂P := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            simp [f]
          _ = (P Sᶜ).toReal := by simp [measureReal_def]
      have hsum_prob : cS + (P Sᶜ).toReal = 1 := by
        have hadd := prob_add_prob_compl (μ := P) hS_meas
        have htoReal := congr_arg ENNReal.toReal hadd
        rwa [ENNReal.toReal_add hPS_lt_top (measure_ne_top P Sᶜ), ENNReal.toReal_one] at htoReal
      calc
        ‖(∫ ω in S, f ω ∂P) + ∫ ω in Sᶜ, f ω ∂P‖
          ≤ ‖∫ ω in S, f ω ∂P‖ + ‖∫ ω in Sᶜ, f ω ∂P‖ := norm_add_le _ _
        _ ≤ cS * ‖∫ ω, f ω ∂Q‖ + (P Sᶜ).toReal := by
          rw [hS_int, norm_smul, Real.norm_of_nonneg hcS_pos.le]
          exact add_le_add le_rfl hcompl_norm
        _ ≤ cS * (1 - κQ * ‖t‖ ^ 2) + (1 - cS) := by
          have h1 : cS * ‖∫ ω, f ω ∂Q‖ ≤ cS * (1 - κQ * ‖t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hboundQ t ht) hcS_pos.le
          linarith
        _ = 1 - cS * κQ * ‖t‖ ^ 2 := by ring
    refine ⟨hfirst, ?_⟩
    have hexp : 1 - cS * κQ / 2 * ‖t‖ ^ 2 ≤ Real.exp (-(cS * κQ / 2 * ‖t‖ ^ 2)) :=
      Real.one_sub_le_exp_neg _
    have hhalf : 1 - cS * κQ * ‖t‖ ^ 2 ≤ 1 - cS * κQ / 2 * ‖t‖ ^ 2 := by
      have hnn : 0 ≤ cS * κQ * ‖t‖ ^ 2 := by positivity
      linarith
    refine hhalf.trans (hexp.trans_eq ?_)
    congr 1
    ring

end Petrov

/-! ### Determinant criterion and complexification of linear dependence -/

section Complexification

/-- For a tuple `Y : Fin d → Ω → 𝕜` of a.e.-measurable random variables over `𝕜` (`ℝ` or `ℂ`) on a
probability space `(Ω, P)`, `Y` is `P`-linearly dependent over `𝕜` if and only if the `d × d`
determinant of `d` independent copies vanishes `P^d`-almost surely. -/
theorem linearDep_iff_measurePi_det_eq_zero {Ω 𝕜 : Type*} [MeasurableSpace Ω]
    [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {Y : Fin d → Ω → 𝕜}
    (hYm : ∀ i, AEMeasurable (Y i) P) :
    LinearDep P Y ↔
      (fun ω : Fin d → Ω ↦ (Matrix.of fun j i ↦ Y i (ω j)).det) =ᵐ[Measure.pi fun _ ↦ P] 0 := by
  constructor
  · rintro ⟨α, hα, hsum⟩
    have hall : ∀ j : Fin d, ∀ᵐ ω : Fin d → Ω ∂(Measure.pi fun _ ↦ P),
        ∑ i, α i * Y i (ω j) = 0 := fun j ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ P) j).quasiMeasurePreserving.ae hsum
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    let M : Matrix (Fin d) (Fin d) 𝕜 := Matrix.of fun j i ↦ Y i (ω j)
    have hmul : M *ᵥ α = 0 := by
      ext j
      simpa [M, mulVec, dotProduct, mul_comm] using hω j
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨α, hα, hmul⟩
  · induction d with
    | zero =>
      intro hdet
      have h1 : ∀ᵐ _ : Fin 0 → Ω ∂(Measure.pi fun _ ↦ P), (1 : 𝕜) = 0 := by
        filter_upwards [hdet] with ω hω
        simp at hω
      obtain ⟨_, h10⟩ := h1.exists
      exact (one_ne_zero h10).elim
    | succ d ih =>
      intro hdet
      let Z : Fin (d + 1) → Ω → 𝕜 := fun i ↦ (hYm i).mk (Y i)
      have hYZ : ∀ i, Y i =ᵐ[P] Z i := fun i ↦ (hYm i).ae_eq_mk
      have hZm : ∀ i, Measurable (Z i) := fun i ↦ (hYm i).measurable_mk
      rw [linearDep_congr hYZ]
      have hYZ_pi : ∀ j i : Fin (d + 1),
          ∀ᵐ ω : Fin (d + 1) → Ω ∂(Measure.pi fun _ ↦ P), Y i (ω j) = Z i (ω j) := fun j i ↦
        (MeasureTheory.measurePreserving_eval (fun _ : Fin (d + 1) ↦ P) j).quasiMeasurePreserving.ae
          (hYZ i)
      have hdetZ : (fun ω : Fin (d + 1) → Ω ↦ (Matrix.of fun j i ↦ Z i (ω j)).det) =ᵐ[
          Measure.pi fun _ ↦ P] 0 := by
        filter_upwards [hdet, ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hYZ_pi j)] with ω hω hZω
        have hmat : (Matrix.of fun j i ↦ Z i (ω j)) = Matrix.of fun j i ↦ Y i (ω j) := by
          ext j i
          exact (hZω j i).symm
        simpa [hmat] using hω
      let C : Fin (d + 1) → (Fin d → Ω) → 𝕜 := fun i ω' ↦
        (-1 : 𝕜) ^ ((Fin.last d : ℕ) + (i : ℕ)) *
          (Matrix.of fun j : Fin d ↦ fun k : Fin d ↦ Z (i.succAbove k) (ω' j)).det
      have hCm : ∀ i, Measurable (C i) := by
        intro i
        refine measurable_const.mul ?_
        have hdet_eq :
            (fun ω' : Fin d → Ω ↦
              (Matrix.of fun j : Fin d ↦ fun k : Fin d ↦ Z (i.succAbove k) (ω' j)).det) =
              fun ω' ↦ ∑ σ : Equiv.Perm (Fin d),
                Equiv.Perm.sign σ • ∏ j : Fin d, Z (i.succAbove j) (ω' (σ j)) := by
          ext ω'
          simp [Matrix.det_apply]
        rw [hdet_eq]
        refine Finset.measurable_sum _ fun σ _ ↦ ?_
        have hprod : Measurable fun ω' : Fin d → Ω ↦
            ∏ j : Fin d, Z (i.succAbove j) (ω' (σ j)) :=
          Finset.measurable_prod _ fun j _ ↦ (hZm _).comp (measurable_pi_apply (σ j))
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, hprod]
      by_cases hallC : ∀ i : Fin (d + 1), C i =ᵐ[Measure.pi fun _ ↦ P] 0
      · have hminor0 : (fun ω' : Fin d → Ω ↦
            (Matrix.of fun j : Fin d ↦ fun k : Fin d ↦ Z ((Fin.last d).succAbove k) (ω' j)).det)
              =ᵐ[Measure.pi fun _ ↦ P] 0 := by
          filter_upwards [hallC (Fin.last d)] with ω' hω'
          have hsign : (-1 : 𝕜) ^ ((Fin.last d : ℕ) + (Fin.last d : ℕ)) ≠ 0 :=
            pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
          exact (mul_eq_zero.mp hω').resolve_left hsign
        obtain ⟨β, hβ, hβsum⟩ := ih (fun k ↦ (hZm ((Fin.last d).succAbove k)).aemeasurable) hminor0
        let α : Fin (d + 1) → 𝕜 := @Fin.snoc d (fun _ ↦ 𝕜) β 0
        refine ⟨α, ?_, ?_⟩
        · intro h0
          apply hβ
          ext k
          simpa [α, Fin.snoc_castSucc] using congr_fun h0 k.castSucc
        · filter_upwards [hβsum] with ω hω
          change (∑ j : Fin (d + 1), α j * Z j ω) = 0
          rw [Fin.sum_univ_castSucc]
          simpa [α, Fin.snoc_castSucc, Fin.snoc_last, Fin.succAbove_last] using hω
      · push Not at hallC
        obtain ⟨i₀, hi₀⟩ := hallC
        let mp := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (d + 1) ↦ P) (Fin.last d)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Ω) (Fin.last d)
        have hdet_prod : ∀ᵐ p : Ω × (Fin d → Ω) ∂(P.prod (Measure.pi fun _ ↦ P)),
            (Matrix.of fun j i ↦ Z i (e.symm p j)).det = 0 := by
          have hmp_symm := mp.symm
          exact hmp_symm.quasiMeasurePreserving.ae hdetZ
        have hexpand : ∀ p : Ω × (Fin d → Ω),
            (Matrix.of fun j i ↦ Z i (e.symm p j)).det =
              ∑ i : Fin (d + 1), C i p.2 * Z i p.1 := by
          intro p
          rw [Matrix.det_succ_row _ (Fin.last d)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlast_app : e.symm p (Fin.last d) = p.1 := by
            simp [e, MeasurableEquiv.piFinSuccAbove]
          have hsucc_app : ∀ j : Fin d, e.symm p ((Fin.last d).succAbove j) = p.2 j := by
            intro j
            simp [e, MeasurableEquiv.piFinSuccAbove]
          have hsub :
              ((Matrix.of fun j' i' ↦ Z i' (e.symm p j')).submatrix
                (Fin.last d).succAbove i.succAbove) =
                Matrix.of fun j : Fin d ↦ fun k : Fin d ↦ Z (i.succAbove k) (p.2 j) := by
            ext j k
            simp only [Matrix.submatrix_apply, Matrix.of_apply]
            rw [hsucc_app j]
          rw [hsub]
          simp only [Matrix.of_apply, hlast_app, C]
          ring
        have hsum_prod : ∀ᵐ p : Ω × (Fin d → Ω) ∂(P.prod (Measure.pi fun _ ↦ P)),
            ∑ i : Fin (d + 1), C i p.2 * Z i p.1 = 0 := by
          filter_upwards [hdet_prod] with p hp
          rwa [← hexpand p]
        have hae_swap : ∀ᵐ ω' : Fin d → Ω ∂(Measure.pi fun _ ↦ P),
            ∀ᵐ ω : Ω ∂P, ∑ i : Fin (d + 1), C i ω' * Z i ω = 0 := by
          have hswap := Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin d ↦ P) (ν := P)
          have h1 : ∀ᵐ q : (Fin d → Ω) × Ω ∂((Measure.pi fun _ ↦ P).prod P),
              ∑ i : Fin (d + 1), C i q.1 * Z i q.2 = 0 :=
            hswap.quasiMeasurePreserving.ae hsum_prod
          have hmeas_q : MeasurableSet
              {q : (Fin d → Ω) × Ω | ∑ i : Fin (d + 1), C i q.1 * Z i q.2 = 0} :=
            measurableSet_eq_fun
              (Finset.measurable_sum _ fun i _ ↦
                ((hCm i).comp measurable_fst).mul ((hZm i).comp measurable_snd))
              measurable_const
          exact (Measure.ae_prod_iff_ae_ae hmeas_q).mp h1
        have hnot_ae : ¬ (∀ᵐ ω' : Fin d → Ω ∂(Measure.pi fun _ ↦ P), C i₀ ω' = 0) := hi₀
        have hex_ω' : ∃ ω' : Fin d → Ω, C i₀ ω' ≠ 0 ∧
            (∀ᵐ ω : Ω ∂P, ∑ i : Fin (d + 1), C i ω' * Z i ω = 0) := by
          by_contra hall
          apply hnot_ae
          filter_upwards [hae_swap] with ω' hω'
          by_contra hne
          exact hall ⟨ω', hne, hω'⟩
        obtain ⟨ω', hne, hω'⟩ := hex_ω'
        refine ⟨fun i ↦ C i ω', ?_, hω'⟩
        intro h0
        exact hne (congr_fun h0 i₀)

/-- If for every `k : Fin (d + 1)` the real combination
`Re(X_1) + k Im(X_1), …, Re(X_d) + k Im(X_d)` is `ℝ`-linearly dependent under `P`, then
`X_1, …, X_d` are `ℂ`-linearly dependent under `P`. -/
theorem linearDep_complex_of_fin_real_comb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℂ}
    (hXm : ∀ i, AEMeasurable (X i) P)
    (hfin : ∀ k : Fin (d + 1), LinearDep P (fun i ω ↦ (X i ω).re + (k : ℝ) * (X i ω).im)) :
    LinearDep P X := by
  have hYm : ∀ k : Fin (d + 1), ∀ i : Fin d,
      AEMeasurable (fun ω ↦ (X i ω).re + (k : ℝ) * (X i ω).im) P := fun k i ↦
    (Complex.continuous_re.measurable.comp_aemeasurable (hXm i)).add
      ((Complex.continuous_im.measurable.comp_aemeasurable (hXm i)).const_mul (k : ℝ))
  have hk : ∀ k : Fin (d + 1),
      ∀ᵐ ω : Fin d → Ω ∂(Measure.pi fun _ ↦ P),
        (Matrix.of fun j i ↦ (X i (ω j)).re + (k : ℝ) * (X i (ω j)).im).det = 0 :=
    fun k ↦ (linearDep_iff_measurePi_det_eq_zero P (hYm k)).mp (hfin k)
  rw [linearDep_iff_measurePi_det_eq_zero P hXm]
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j i ↦ ((X i (ω j)).re : ℂ)
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j i ↦ ((X i (ω j)).im : ℂ)
  let p : ℂ[X] := ((Polynomial.X : ℂ[X]) • B.map Polynomial.C + A.map Polynomial.C).det
  have hdeg : p.natDegree < Fintype.card (Fin (d + 1)) := by
    have hle : p.natDegree ≤ Fintype.card (Fin d) := Polynomial.natDegree_det_X_add_C_le B A
    simp only [Fintype.card_fin] at hle ⊢
    exact Nat.lt_succ_of_le hle
  have heval_eq : ∀ z : ℂ,
      p.eval z = (Matrix.of fun j i ↦ ((X i (ω j)).re : ℂ) + z * ((X i (ω j)).im : ℂ)).det := by
    intro z
    have hhom : Polynomial.evalRingHom z p =
        ((Polynomial.evalRingHom z).mapMatrix
          ((Polynomial.X : ℂ[X]) • B.map Polynomial.C + A.map Polynomial.C)).det :=
      RingHom.map_det (Polynomial.evalRingHom z) _
    have hmat_eq :
        (Polynomial.evalRingHom z).mapMatrix
            ((Polynomial.X : ℂ[X]) • B.map Polynomial.C + A.map Polynomial.C) =
          Matrix.of fun j i ↦ ((X i (ω j)).re : ℂ) + z * ((X i (ω j)).im : ℂ) := by
      ext j i
      simp only [A, B, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hmat_eq] at hhom
    simpa using hhom
  have hf_inj : Function.Injective (fun k : Fin (d + 1) ↦ (k : ℂ)) := fun k₁ k₂ h ↦ by
    ext
    exact Nat.cast_injective h
  have heval_zero : ∀ k : Fin (d + 1), p.eval (k : ℂ) = 0 := by
    intro k
    rw [heval_eq]
    have hk_real := hω k
    have hcast :
        (Matrix.of fun j i ↦ ((X i (ω j)).re : ℂ) + (k : ℂ) * ((X i (ω j)).im : ℂ)).det =
          ((Algebra.ofId ℝ ℂ).toRingHom.mapMatrix
            (Matrix.of fun j i ↦ (X i (ω j)).re + (k : ℝ) * (X i (ω j)).im)).det := by
      congr 1
      ext j i
      simp
    rw [hcast, ← RingHom.map_det, hk_real, map_zero]
  have hp0 : p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf_inj heval_zero hdeg
  have hi := heval_eq Complex.I
  rw [hp0, Polynomial.eval_zero] at hi
  have hcomplex :
      (Matrix.of fun j i ↦ ((X i (ω j)).re : ℂ) + Complex.I * ((X i (ω j)).im : ℂ)) =
        Matrix.of fun j i ↦ X i (ω j) := by
    ext j i
    simpa [mul_comm] using Complex.re_add_im (X i (ω j))
  rw [hcomplex] at hi
  exact hi.symm

/-- If for all `a, b ∈ ℝ` the real combinations `a Re(X_1) + b Im(X_1), …, a Re(X_d) + b Im(X_d)`
are `ℝ`-linearly dependent under `P`, then `X_1, …, X_d` are `ℂ`-linearly dependent under `P`. -/
theorem linearDep_complex_of_forall_real_comb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℂ}
    (hXm : ∀ i, AEMeasurable (X i) P)
    (hall : ∀ a b : ℝ, LinearDep P (fun i ω ↦ a * (X i ω).re + b * (X i ω).im)) :
    LinearDep P X := by
  refine linearDep_complex_of_fin_real_comb P hXm fun k ↦ ?_
  simpa [one_mul] using hall 1 (k : ℝ)

/-- For every non-degenerate `ℂ^d`-valued tuple `X : Fin d → Ω → ℂ` on a probability space
`(Ω, P)`, there exist `a, b ∈ ℝ` with `a^2 + b^2 = 1` such that `a Re(X) + b Im(X)` is
non-degenerate over `ℝ`. -/
theorem exists_real_comb_isNonDegenerateTuple {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℂ}
    (hXm : ∀ i, AEMeasurable (X i) P) (hnd : IsNonDegenerate P X) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      IsNonDegenerate P (fun i ω ↦ a * (X i ω).re + b * (X i ω).im) := by
  let X1 : Fin (d + 1) → Ω → ℂ := @Fin.snoc d (fun _ ↦ Ω → ℂ) X (fun _ ↦ 1)
  have hnot_dep : ¬ LinearDep P X1 :=
    (isNonDegenerate_iff_append_one P X).mp hnd
  have hsnoc_m : ∀ j : Fin (d + 1), AEMeasurable (X1 j) P := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp [X1, aemeasurable_const]
    · intro i
      simpa [X1, Fin.snoc_castSucc] using hXm i
  have hex : ∃ a₀ b₀ : ℝ,
      ¬ LinearDep P (fun j ω ↦ a₀ * (X1 j ω).re + b₀ * (X1 j ω).im) := by
    by_contra! hall
    exact hnot_dep (linearDep_complex_of_forall_real_comb P hsnoc_m hall)
  obtain ⟨a₀, b₀, hnot⟩ := hex
  have ha₀_ne : a₀ ≠ 0 := by
    intro ha0
    apply hnot
    refine ⟨Pi.single (Fin.last d) 1, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 (Fin.last d)
      simp at this
    · refine ae_of_all P fun ω ↦ ?_
      change (∑ i : Fin (d + 1), (Pi.single (Fin.last d) (1 : ℝ) : Fin (d + 1) → ℝ) i *
        (a₀ * (X1 i ω).re + b₀ * (X1 i ω).im)) = 0
      rw [Fintype.sum_eq_single (Fin.last d)]
      · simp [X1, ha0]
      · intro j hj
        simp [hj]
  set r : ℝ := Real.sqrt (a₀ ^ 2 + b₀ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  refine ⟨a₀ / r, b₀ / r, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self (by positivity)]
  · rw [isNonDegenerate_iff_append_one]
    intro hdep_norm
    apply hnot
    obtain ⟨β, hβ, hβsum⟩ := hdep_norm
    let γ : Fin (d + 1) → ℝ :=
      @Fin.snoc d (fun _ ↦ ℝ) (fun i ↦ r⁻¹ * β i.castSucc) (a₀⁻¹ * β (Fin.last d))
    refine ⟨γ, ?_, ?_⟩
    · intro hγ0
      apply hβ
      ext j
      refine Fin.lastCases ?_ ?_ j
      · have hlast := congr_fun hγ0 (Fin.last d)
        simp only [γ, Fin.snoc_last, Pi.zero_apply] at hlast
        exact (mul_eq_zero.mp hlast).resolve_left (inv_ne_zero ha₀_ne)
      · intro i
        have hi := congr_fun hγ0 i.castSucc
        simp only [γ, Fin.snoc_castSucc, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hr_pos.ne')
    · filter_upwards [hβsum] with ω hω
      let Ynorm : Fin (d + 1) → Ω → ℝ :=
        @Fin.snoc d (fun _ ↦ Ω → ℝ)
          (fun i ω ↦ a₀ / r * (X i ω).re + b₀ / r * (X i ω).im) (fun _ ↦ 1)
      have h1 : (∑ j : Fin (d + 1), β j * Ynorm j ω) = 0 := hω
      change (∑ j : Fin (d + 1), γ j * (a₀ * (X1 j ω).re + b₀ * (X1 j ω).im)) = 0
      rw [Fin.sum_univ_castSucc] at h1 ⊢
      simp only [γ, X1, Ynorm, Fin.snoc_castSucc, Fin.snoc_last, Complex.one_re, Complex.one_im,
        mul_one, mul_zero, add_zero] at h1 ⊢
      have hinit :
          (∑ i : Fin d, r⁻¹ * β i.castSucc * (a₀ * (X i ω).re + b₀ * (X i ω).im)) =
            ∑ i : Fin d, β i.castSucc * (a₀ / r * (X i ω).re + b₀ / r * (X i ω).im) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hlast_cancel : a₀⁻¹ * β (Fin.last d) * a₀ = β (Fin.last d) := by
        rw [mul_right_comm, inv_mul_cancel₀ ha₀_ne, one_mul]
      rw [hinit, hlast_cancel]
      exact h1

/-- For every non-degenerate `EuclideanSpace ℂ (Fin d)`-valued random vector `X` on a probability
space `(Ω, P)`, there exist `a, b ∈ ℝ` with `a^2 + b^2 = 1` such that the coordinatewise real
projection `ω ↦ (i ↦ a Re(X_i(ω)) + b Im(X_i(ω)))` in `EuclideanSpace ℝ (Fin d)` is
non-degenerate over `ℝ`. -/
theorem exists_real_comb_isNonDegenerate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℂ (Fin d)}
    (hXm : AEMeasurable X P) (hnd : IsNonDegenerateVec P X) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      IsNonDegenerateReal P
        (fun ω ↦ WithLp.toLp 2 fun i ↦ a * (X ω i).re + b * (X ω i).im) := by
  have hcoord : ∀ i : Fin d, AEMeasurable (fun ω ↦ X ω i) P := fun i ↦
    (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable hXm
  obtain ⟨a, b, hab, hnd_re⟩ :=
    exists_real_comb_isNonDegenerateTuple P hcoord (isNonDegenerateVec_iff.mp hnd)
  exact ⟨a, b, hab, isNonDegenerateVec_iff.mpr hnd_re⟩

/-- Counterexample showing that `ℂ`-linear dependence of a `ℂ^2`-valued random vector does not
imply `ℝ`-linear dependence of all scalar real-imaginary combinations: on `Bool` with the uniform
probability measure, the measurable random vector `X = (Z, i Z)` with `Z(false) = 1` and
`Z(true) = i` is `ℂ`-linearly dependent (`i X_0 - X_1 = 0`), whereas at `(a, b) = (1, 0)` its real
part `Re(X) = (Re Z, -Im Z)` is `ℝ`-linearly independent. -/
theorem not_forall_real_comb_linearDep_of_linearDep_complex :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin 2 → Bool → ℂ),
      (∀ i, Measurable (X i)) ∧ LinearDep P X ∧
        ¬ LinearDep P (fun i ω ↦ (1 : ℝ) * (X i ω).re + (0 : ℝ) * (X i ω).im) ∧
        ¬ ∀ a b : ℝ, LinearDep P (fun i ω ↦ a * (X i ω).re + b * (X i ω).im) := by
  let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have hP_univ : P Set.univ = 1 := by
    simp only [P, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    have h11 : (1 : ℝ≥0∞) + 1 = 2 := by norm_num
    rw [h11]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hprob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let Z : Bool → ℂ := fun b ↦ if b then Complex.I else 1
  let X : Fin 2 → Bool → ℂ := ![Z, fun b ↦ Complex.I * Z b]
  have hnot10 : ¬ LinearDep P (fun i ω ↦ (1 : ℝ) * (X i ω).re + (0 : ℝ) * (X i ω).im) := by
    rintro ⟨γ, hγ, hsum⟩
    have hfalse_pos : P {false} ≠ 0 := by simp [P]
    have htrue_pos : P {true} ≠ 0 := by simp [P]
    have hf : ∑ i : Fin 2, γ i * ((1 : ℝ) * (X i false).re + (0 : ℝ) * (X i false).im) = 0 := by
      by_contra hne
      apply hfalse_pos
      refine measure_mono_null (fun b hb ↦ ?_) hsum
      rw [Set.mem_singleton_iff.mp hb]
      exact hne
    have ht : ∑ i : Fin 2, γ i * ((1 : ℝ) * (X i true).re + (0 : ℝ) * (X i true).im) = 0 := by
      by_contra hne
      apply htrue_pos
      refine measure_mono_null (fun b hb ↦ ?_) hsum
      rw [Set.mem_singleton_iff.mp hb]
      exact hne
    have hf' : γ 0 = 0 := by simpa [X, Z, Fin.sum_univ_two] using hf
    have ht' : -γ 1 = 0 := by simpa [X, Z, Fin.sum_univ_two] using ht
    apply hγ
    ext i
    fin_cases i
    · exact hf'
    · exact neg_eq_zero.mp ht'
  refine ⟨P, hprob, X, fun i ↦ measurable_of_finite _, ?_, hnot10, fun hall ↦ hnot10 (hall 1 0)⟩
  refine ⟨![Complex.I, -1], ?_, ?_⟩
  · intro h0
    have := congr_fun h0 0
    simp [Complex.I_ne_zero] at this
  · refine ae_of_all P fun b ↦ ?_
    simp [X, Fin.sum_univ_two]

end Complexification

end Papers.arxiv_2301_06973
