module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Dienstbier, F. Liers, J. Rolfes, "A
   Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints
   Determined by Simple Functions", arXiv:2310.05612, https://arxiv.org/abs/2310.05612. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05612.ProblemSetting
public import Papers.arxiv_2310_05612.GridAndLipschitz
public import Papers.arxiv_2310_05612.StrongDuality

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Uniform Dual Bounds and Discretized Safe Approximations

This module formalizes under standard Lean axioms the uniform dual trace and Lipschitz bounds,
discretized semi-infinite inner approximations, and tractable semidefinite and mixed-integer
semidefinite safe approximations for Cases 1 and 2 from J. Dienstbier, F. Liers, and J. Rolfes,
*A Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints
Determined by Simple Functions* (`arXiv:2310.05612`).

## Main declarations

- `momentConfidenceAmbigSet`, `SatisfiesUrysohnApproxOn`, `dualContinuousFunc`, `trueDualFunc`,
  `IsContinuousDualFeasible`, `isContinuousDualFeasible_iff_isDualMomentFeasible`,
  `IsTrueDualFeasible`, `isSimpleDROFeasible_of_isTrueDualFeasible`
- `erratum_lemma1_unbounded_trace_on_boundary_mu`, `trace_bounds_of_continuousDualFeasible`,
  `uniform_lipschitz_of_continuousDualFeasible`
- `erratum_lemma2_paperQuadPoly_sign_mismatch`, `erratum_lemma2_unweighted_levelSet_mismatch`,
  `trueDualFunc_nonneg_of_grid`, `dualContinuousFunc_nonneg_of_grid`
- `IsCase1SIPFeasible`, `IsCase1SDPFeasible`, `isCase1SIPFeasible_of_isCase1SDPFeasible`,
  `isCase1Feasible_of_isCase1SDPFeasible`, `isCase1Feasible_trueMoment_of_isCase1SDPFeasible`
- `IsCase2SIPFeasible`, `IsCase2MISDPFeasible`, `isCase2SIPFeasible_of_isCase2MISDPFeasible`,
  `isCase2Feasible_of_isCase2MISDPFeasible`, `isCase2SIPFeasible_of_isCase2MISDPFeasible_univ_conf`,
  `isCase2Feasible_of_isCase2MISDPFeasible_univ_conf`,
  `isSimpleDROFeasible_trueMoment_of_isCase2MISDPFeasible`

## Source correspondence

- `dist-rob-indicator-functions.tex`, lines 69–258: `momentConfidenceAmbigSet`,
  `IsContinuousDualFeasible`, `erratum_lemma1_unbounded_trace_on_boundary_mu`,
  `trace_bounds_of_continuousDualFeasible`, `uniform_lipschitz_of_continuousDualFeasible`,
  `erratum_lemma2_paperQuadPoly_sign_mismatch`, `erratum_lemma2_unweighted_levelSet_mismatch`,
  `trueDualFunc_nonneg_of_grid`, `dualContinuousFunc_nonneg_of_grid`.
- `dist-rob-indicator-functions.tex`, lines 267–396: `IsCase1SIPFeasible`, `IsCase1SDPFeasible`,
  `isCase1SIPFeasible_of_isCase1SDPFeasible`, `isCase1Feasible_of_isCase1SDPFeasible`,
  `IsCase2SIPFeasible`, `IsCase2MISDPFeasible`, `isCase2SIPFeasible_of_isCase2MISDPFeasible`,
  `isCase2Feasible_of_isCase2MISDPFeasible`.

## Formalization Notes

- **Uniform Lipschitz lemma (`dist-rob-indicator-functions.tex`, lines 141–210)**: Boundary means
  $\mu \in \partial T_i$ allow $\mathbb{1}_{T_i}^c(\mu) < \varepsilon_i$ and unbounded traces
  (`erratum_lemma1_unbounded_trace_on_boundary_mu`); requiring $\Sigma \succ 0$,
  $\varepsilon_\mu, \varepsilon_\Sigma > 0$, and
  $\varepsilon_i \le \mathrm{sign}(\varepsilon_i)\mathbb{1}_{T_i}^c(\mu)$ yields uniform bounds
  (`trace_bounds_of_continuousDualFeasible`, `uniform_lipschitz_of_continuousDualFeasible`).
- **Discretized inner approximation (`dist-rob-indicator-functions.tex`, lines 223–255)**: $f^c$
  contains `dualQuadPoly` rather than `paperQuadPoly` and weights confidence jumps by $y_i$
  (`erratum_lemma2_paperQuadPoly_sign_mismatch`, `erratum_lemma2_unweighted_levelSet_mismatch`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2310_05612

/-! ### 1. Moment–Confidence Ambiguity Sets, Dual Slacks, and Uniform Lipschitz Bounds -/

/-- Axis-aligned origin-anchored cube `[0, M]^m = hypercube 0 (M, ..., M)`. -/
def scaledUnitCube (m : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  hypercube 0 (WithLp.toLp 2 fun _ ↦ M)

lemma scaledUnitCube_def (m : ℕ) (M : ℝ) :
    scaledUnitCube m M = hypercube 0 (WithLp.toLp 2 fun _ ↦ M) := rfl

@[simp, grind =]
lemma mem_scaledUnitCube_iff {m : ℕ} {M : ℝ} {t : EuclideanSpace ℝ (Fin m)} :
    t ∈ scaledUnitCube m M ↔ ∀ j : Fin m, 0 ≤ t.ofLp j ∧ t.ofLp j ≤ M := by
  simp [scaledUnitCube, mem_hypercube_iff]

/-- Every grid point of `cubeGridFinset m N δ` lies in `scaledUnitCube m (N * δ)`. -/
theorem cubeGridFinset_subset_scaledUnitCube {m N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ cubeGridFinset m N δ) :
    t ∈ scaledUnitCube m ((N : ℝ) * δ) :=
  mem_scaledUnitCube_iff.mpr ((mem_cubeGridFinset_iff_mem_cubeGridSet hδ).mp ht).1

private lemma quadBlockSymm_eq_firstMomentSymm {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    quadBlockSymm S μ epsMu t = firstMomentSymm S μ epsMu t := by
  ext (i | ⟨⟨⟩⟩) (j | ⟨⟨⟩⟩) <;> simp

/-- Exact expression of `dualQuadPoly` in terms of `firstMomentSymm` and `posSecondMomentSymm`. -/
theorem dualQuadPoly_eq_moment_inner {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
    (Y₂ : Matrix.SymmFrobenius (Fin m)) (t : EuclideanSpace ℝ (Fin m)) :
    dualQuadPoly S μ epsMu Y₁ Y₂ t =
      -inner ℝ (firstMomentSymm S μ epsMu t) Y₁ + inner ℝ (posSecondMomentSymm μ t) Y₂ := by
  rw [dualQuadPoly_def, quadBlockSymm_eq_firstMomentSymm, posSecondMomentSymm_def]

/-- Exact expression of `paperQuadPoly` in terms of `firstMomentSymm` and `posSecondMomentSymm`. -/
theorem paperQuadPoly_eq_moment_inner {m : ℕ} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
    (Y₂ : Matrix.SymmFrobenius (Fin m)) (t : EuclideanSpace ℝ (Fin m)) :
    paperQuadPoly S μ epsMu Y₁ Y₂ t =
      inner ℝ (firstMomentSymm S μ epsMu t) Y₁ + inner ℝ (posSecondMomentSymm μ t) Y₂ := by
  rw [paperQuadPoly_def, quadBlockSymm_eq_firstMomentSymm, posSecondMomentSymm_def]

/-- Every finite Borel measure supported on a bounded set `T` has finite second moment. -/
theorem memLp_two_id_of_isBounded_of_compl_eq_zero {m : ℕ} {T : Set (EuclideanSpace ℝ (Fin m))}
    (hBdd : Bornology.IsBounded T) (P : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure P]
    (hPTc : P Tᶜ = 0) : MemLp id 2 P := by
  obtain ⟨C, hC⟩ := hBdd.subset_closedBall 0
  let B : ℝ := max C 0
  have hae : ∀ᵐ t ∂P, ‖‖(id t : EuclideanSpace ℝ (Fin m))‖ ^ 2‖ ≤ B ^ 2 := ae_iff.mpr <|
    measure_mono_null (t := Tᶜ) (fun t ht (htT : t ∈ T) ↦ ht <| by
      rw [id_eq, Real.norm_of_nonneg (sq_nonneg ‖t‖)]
      exact pow_le_pow_left₀ (norm_nonneg t)
        ((mem_closedBall_zero_iff.mp (hC htT)).trans (le_max_left C 0)) 2) hPTc
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    ((integrable_const (B ^ 2)).mono' (aestronglyMeasurable_id.norm.pow 2) hae)

/-- Unapproximated moment-and-confidence ambiguity set on `T ⊆ EuclideanSpace ℝ (Fin m)`. -/
def momentConfidenceAmbigSet {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (TSet : I → Set (EuclideanSpace ℝ (Fin m))) :
    Set (Measure (EuclideanSpace ℝ (Fin m))) :=
  {P | IsFiniteMeasure P ∧ P Tᶜ = 0 ∧ MemLp id 2 P ∧
    (∫ t, firstMomentSymm S μ epsMu t ∂P) ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
    (∫ t, secondMomentSymm μ t ∂P) - (-(epsSigma • S)) ∈ ProperCone.psdCone (Fin m) ∧
    ∀ i : I, ε i ≤ signReal (ε i) * P.real (TSet i)}

lemma momentConfidenceAmbigSet_def {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (TSet : I → Set (EuclideanSpace ℝ (Fin m))) :
    momentConfidenceAmbigSet T S μ epsMu epsSigma ε TSet =
      {P | IsFiniteMeasure P ∧ P Tᶜ = 0 ∧ MemLp id 2 P ∧
        (∫ t, firstMomentSymm S μ epsMu t ∂P) ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
        (∫ t, secondMomentSymm μ t ∂P) - (-(epsSigma • S)) ∈ ProperCone.psdCone (Fin m) ∧
        ∀ i : I, ε i ≤ signReal (ε i) * P.real (TSet i)} := rfl

@[simp, grind =]
lemma mem_momentConfidenceAmbigSet_iff {m : ℕ} {I : Type*} {T : Set (EuclideanSpace ℝ (Fin m))}
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))}
    {P : Measure (EuclideanSpace ℝ (Fin m))} :
    P ∈ momentConfidenceAmbigSet T S μ epsMu epsSigma ε TSet ↔
      IsFiniteMeasure P ∧ P Tᶜ = 0 ∧ MemLp id 2 P ∧
        (∫ t, firstMomentSymm S μ epsMu t ∂P) ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
        (∫ t, secondMomentSymm μ t ∂P) - (-(epsSigma • S)) ∈ ProperCone.psdCone (Fin m) ∧
        ∀ i : I, ε i ≤ signReal (ε i) * P.real (TSet i) := .rfl

/-- Domain-localized Urysohn continuous approximation property on `T ⊆ Ω`. -/
def SatisfiesUrysohnApproxOn {Ω : Type*} [TopologicalSpace Ω] (T : Set Ω) {k : ℕ} {I : Type*}
    (x : Fin k → ℝ) (X : Fin k → Set Ω) (Xc : Fin k → C(Ω, ℝ))
    (ε : I → ℝ) (TSet : I → Set Ω) (Tc : I → C(Ω, ℝ)) : Prop :=
  (∀ i, ∀ t ∈ T, x i * (X i).indicator 1 t ≤ x i * Xc i t) ∧
    (∀ i, ∀ t ∈ T, signReal (ε i) * Tc i t ≤ signReal (ε i) * (TSet i).indicator 1 t)

lemma satisfiesUrysohnApproxOn_def {Ω : Type*} [TopologicalSpace Ω] (T : Set Ω) {k : ℕ}
    {I : Type*} (x : Fin k → ℝ) (X : Fin k → Set Ω) (Xc : Fin k → C(Ω, ℝ))
    (ε : I → ℝ) (TSet : I → Set Ω) (Tc : I → C(Ω, ℝ)) :
    SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc =
      ((∀ i, ∀ t ∈ T, x i * (X i).indicator 1 t ≤ x i * Xc i t) ∧
        (∀ i, ∀ t ∈ T, signReal (ε i) * Tc i t ≤ signReal (ε i) * (TSet i).indicator 1 t)) := rfl

@[simp, grind =]
lemma satisfiesUrysohnApproxOn_iff {Ω : Type*} [TopologicalSpace Ω] {T : Set Ω} {k : ℕ}
    {I : Type*} {x : Fin k → ℝ} {X : Fin k → Set Ω} {Xc : Fin k → C(Ω, ℝ)}
    {ε : I → ℝ} {TSet : I → Set Ω} {Tc : I → C(Ω, ℝ)} :
    SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc ↔
      (∀ i, ∀ t ∈ T, x i * (X i).indicator 1 t ≤ x i * Xc i t) ∧
        (∀ i, ∀ t ∈ T, signReal (ε i) * Tc i t ≤ signReal (ε i) * (TSet i).indicator 1 t) := .rfl

/-- Global `SatisfiesUrysohnApprox` implies `SatisfiesUrysohnApproxOn T` on any subset `T`. -/
theorem SatisfiesUrysohnApprox.on_set {Ω : Type*} [TopologicalSpace Ω] (T : Set Ω) {k : ℕ}
    {I : Type*} {x : Fin k → ℝ} {X : Fin k → Set Ω} {Xc : Fin k → C(Ω, ℝ)}
    {ε : I → ℝ} {TSet : I → Set Ω} {Tc : I → C(Ω, ℝ)}
    (h : SatisfiesUrysohnApprox x X Xc ε TSet Tc) :
    SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc := ⟨fun i t _ ↦ h.1 i t, fun i t _ ↦ h.2 i t⟩

/-- `SatisfiesUrysohnApproxOn T` is equivalent to `SatisfiesUrysohnApprox` on the subspace `T`. -/
theorem satisfiesUrysohnApproxOn_iff_subtype {Ω : Type*} [TopologicalSpace Ω] (T : Set Ω)
    {k : ℕ} {I : Type*} {x : Fin k → ℝ} {X : Fin k → Set Ω} {Xc : Fin k → C(Ω, ℝ)}
    {ε : I → ℝ} {TSet : I → Set Ω} {Tc : I → C(Ω, ℝ)} :
    SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc ↔
      SatisfiesUrysohnApprox x (fun j ↦ (↑) ⁻¹' X j) (fun j ↦ (Xc j).restrict T)
        ε (fun i ↦ (↑) ⁻¹' TSet i) (fun i ↦ (Tc i).restrict T) := by
  rw [satisfiesUrysohnApproxOn_iff, satisfiesUrysohnApprox_iff]
  have hind : ∀ (A : Set Ω) (t : Ω) (ht : t ∈ T),
      ((↑) ⁻¹' A : Set T).indicator (1 : T → ℝ) ⟨t, ht⟩ = A.indicator (1 : Ω → ℝ) t := by
    intro A t ht; by_cases hA : t ∈ A <;> simp [hA]
  exact and_congr ⟨fun h j ⟨t, ht⟩ ↦ by rw [hind]; exact h j t ht,
      fun h j t ht ↦ by have hj := h j ⟨t, ht⟩; rwa [hind] at hj⟩
    ⟨fun h i ⟨t, ht⟩ ↦ by rw [hind]; exact h i t ht,
      fun h i t ht ↦ by have hi := h i ⟨t, ht⟩; rwa [hind] at hi⟩

/-- Continuous dual slack function `f^c(t)` associated with Urysohn continuous approximators. -/
def dualContinuousFunc {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ)
    (Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ j : Fin k, x j * Xc j t) + dualQuadPoly S μ epsMu Y₁ Y₂ t -
    ∑ i : I, signReal (ε i) * Tc i t * y i

lemma dualContinuousFunc_def {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ)
    (Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) :
    dualContinuousFunc x Xc S μ epsMu ε Tc y Y₁ Y₂ t =
      (∑ j : Fin k, x j * Xc j t) + dualQuadPoly S μ epsMu Y₁ Y₂ t -
        ∑ i : I, signReal (ε i) * Tc i t * y i := rfl

/-- Exact discontinuous indicator dual slack function `f(t)`. -/
def trueDualFunc {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ j : Fin k, x j * (X j).indicator 1 t) + dualQuadPoly S μ epsMu Y₁ Y₂ t -
    ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t * y i

lemma trueDualFunc_def {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) :
    trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t =
      (∑ j : Fin k, x j * (X j).indicator 1 t) + dualQuadPoly S μ epsMu Y₁ Y₂ t -
        ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t * y i := rfl

/-- Under `SatisfiesUrysohnApproxOn T` and `∀ i, 0 ≤ y i`, `trueDualFunc ≤ dualContinuousFunc`. -/
theorem trueDualFunc_le_dualContinuousFunc_of_mem {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} {x : Fin k → ℝ}
    {X : Fin k → Set (EuclideanSpace ℝ (Fin m))} {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)}
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu : ℝ} {ε : I → ℝ}
    {TSet : I → Set (EuclideanSpace ℝ (Fin m))} {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)}
    {y : I → ℝ} {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hUry : SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc) (hy : ∀ i, 0 ≤ y i)
    {t : EuclideanSpace ℝ (Fin m)} (ht : t ∈ T) :
    trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t ≤
      dualContinuousFunc x Xc S μ epsMu ε Tc y Y₁ Y₂ t := by
  rw [trueDualFunc_def, dualContinuousFunc_def]
  linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hUry.1 j t ht,
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hUry.2 i t ht) (hy i)]

/-- Feasibility of `(y, Y₁, Y₂)` for the continuous semi-infinite dual program on `T`. -/
def IsContinuousDualFeasible {m k : ℕ} {I : Type*} [Fintype I]
    (T : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (x : Fin k → ℝ)
    (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (ε : I → ℝ)
    (Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : Prop :=
  Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
    (∀ i : I, 0 ≤ y i) ∧ b ≤ (∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂ ∧
    ∀ t ∈ T, 0 ≤ dualContinuousFunc x Xc S μ epsMu ε Tc y Y₁ Y₂ t

/-- Feasibility of `(y, Y₁, Y₂)` for the exact-indicator semi-infinite dual program on `T`. -/
def IsTrueDualFeasible {m k : ℕ} {I : Type*} [Fintype I]
    (T : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (x : Fin k → ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : Prop :=
  Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
    (∀ i : I, 0 ≤ y i) ∧ b ≤ (∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂ ∧
    ∀ t ∈ T, 0 ≤ trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t

/-- **Exact-indicator weak duality** over `momentConfidenceAmbigSet`. -/
theorem isSimpleDROFeasible_of_isTrueDualFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {x : Fin k → ℝ}
    {X : Fin k → Set (EuclideanSpace ℝ (Fin m))} (hX : ∀ j, MeasurableSet (X j))
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} (hTSet : ∀ i, MeasurableSet (TSet i))
    {y : I → ℝ} {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hDual : IsTrueDualFeasible T b x X S μ epsMu epsSigma ε TSet y Y₁ Y₂) :
    IsSimpleDROFeasible b (momentConfidenceAmbigSet T S μ epsMu epsSigma ε TSet) X x := by
  obtain ⟨hY₁, hY₂, hy, hobj, hslack⟩ := hDual
  intro P hP
  obtain ⟨hFin, hPTc, hMemLp, hM₁, hM₂, hConf⟩ := mem_momentConfidenceAmbigSet_iff.mp hP
  let _ : IsFiniteMeasure P := hFin
  have hintF := integrable_firstMomentSymm P (hMemLp.integrable one_le_two) S μ epsMu
  have hintP := integrable_posSecondMomentSymm P hMemLp μ
  let L₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit) →L[ℝ] ℝ := innerSL ℝ Y₁
  let L₂ : Matrix.SymmFrobenius (Fin m) →L[ℝ] ℝ := innerSL ℝ Y₂
  let g₁ : EuclideanSpace ℝ (Fin m) → ℝ := fun t ↦ inner ℝ (firstMomentSymm S μ epsMu t) Y₁
  let g₂ : EuclideanSpace ℝ (Fin m) → ℝ := fun t ↦ inner ℝ (posSecondMomentSymm μ t) Y₂
  let gc : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun t ↦ ∑ i : I, signReal (ε i) * (TSet i).indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) t * y i
  have hg₁_int : Integrable g₁ P := by
    rw [show g₁ = fun t ↦ L₁ (firstMomentSymm S μ epsMu t) by ext t; simp [g₁, L₁, real_inner_comm]]
    exact L₁.integrable_comp hintF
  have hg₂_int : Integrable g₂ P := by
    rw [show g₂ = fun t ↦ L₂ (posSecondMomentSymm μ t) by ext t; simp [g₂, L₂, real_inner_comm]]
    exact L₂.integrable_comp hintP
  have hsimp_int : Integrable (simpleFunc x X) P := integrable_simpleFunc P x X hX
  have hgc_each : ∀ i : I, Integrable
      (fun t ↦ signReal (ε i) * (TSet i).indicator (1 : EuclideanSpace ℝ (Fin m) → ℝ) t * y i) P :=
    fun i ↦ (((integrable_const (1 : ℝ)).indicator (hTSet i)).const_mul (signReal (ε i))).mul_const
      (y i)
  have hgc_int : Integrable gc P := integrable_finsetSum Finset.univ fun i _ ↦ hgc_each i
  have hint_nonneg : 0 ≤ ∫ t, trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t ∂P :=
    integral_nonneg_of_ae (ae_iff.mpr <|
      measure_mono_null (t := Tᶜ) (fun t ht (htT : t ∈ T) ↦ ht (hslack t htT)) hPTc)
  have hint_expand : ∫ t, trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t ∂P =
      (∑ j : Fin k, x j * P.real (X j)) - inner ℝ (∫ t, firstMomentSymm S μ epsMu t ∂P) Y₁ +
        inner ℝ (∫ t, posSecondMomentSymm μ t ∂P) Y₂ -
        ∑ i : I, signReal (ε i) * P.real (TSet i) * y i := by
    calc ∫ t, trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t ∂P
      _ = ∫ t, (((simpleFunc x X t - g₁ t) + g₂ t) - gc t) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
            dsimp only [g₁, g₂, gc]
            rw [trueDualFunc_def, simpleFunc_apply, dualQuadPoly_eq_moment_inner]; ring)
      _ = ((∫ t, simpleFunc x X t ∂P - ∫ t, g₁ t ∂P) + ∫ t, g₂ t ∂P) - ∫ t, gc t ∂P := by
          rw [integral_sub (f := fun t ↦ (simpleFunc x X t - g₁ t) + g₂ t) (g := gc)
              ((hsimp_int.sub hg₁_int).add hg₂_int) hgc_int,
            integral_add (f := fun t ↦ simpleFunc x X t - g₁ t) (g := g₂)
              (hsimp_int.sub hg₁_int) hg₂_int,
            integral_sub (f := simpleFunc x X) (g := g₁) hsimp_int hg₁_int]
      _ = _ := by
          rw [integral_simpleFunc_eq_sum P x X hX,
            show ∫ t, g₁ t ∂P = inner ℝ (∫ t, firstMomentSymm S μ epsMu t ∂P) Y₁ by
              simpa [g₁, L₁, real_inner_comm] using L₁.integral_comp_comm hintF,
            show ∫ t, g₂ t ∂P = inner ℝ (∫ t, posSecondMomentSymm μ t ∂P) Y₂ by
              simpa [g₂, L₂, real_inner_comm] using L₂.integral_comp_comm hintP]
          congr 1; dsimp only [gc]; rw [integral_finsetSum Finset.univ fun i _ ↦ hgc_each i]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_mul_const, integral_const_mul, integral_indicator_one (hTSet i)]
  have hM₂_le : inner ℝ (∫ t, posSecondMomentSymm μ t ∂P) Y₂ ≤ epsSigma * inner ℝ S Y₂ := by
    rw [show (∫ t, secondMomentSymm μ t ∂P) - (-(epsSigma • S)) =
        epsSigma • S - ∫ t, posSecondMomentSymm μ t ∂P by
      simp_rw [secondMomentSymm_eq_neg_posSecondMomentSymm]; rw [integral_neg]; abel] at hM₂
    have hnn := ProperCone.inner_nonneg_of_mem_psdCone hM₂ hY₂
    rw [inner_sub_left, inner_smul_left, conj_trivial] at hnn; linarith
  linarith [ProperCone.inner_nonneg_of_mem_psdCone hM₁ hY₁,
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hConf i) (hy i)]

/-- **Rayleigh–Ritz trace inequality**: `c * Y.toMatrix.trace ≤ inner ℝ A Y` for `Y ⪰ 0`. -/
theorem mul_trace_le_inner_of_rayleigh {n : Type*} [Fintype n] {A Y : Matrix.SymmFrobenius n}
    (hY : Y ∈ ProperCone.psdCone n) {c : ℝ}
    (hc : ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A.toMatrix *ᵥ v)) :
    c * Y.toMatrix.trace ≤ inner ℝ A Y := by
  classical
  open scoped MatrixOrder in
  let R := CFC.sqrt Y.toMatrix
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Y.toMatrix)).isHermitian
  have hRR : R * R = Y.toMatrix :=
    CFC.sqrt_mul_sqrt_self Y.toMatrix (ProperCone.mem_psdCone_iff.mp hY).nonneg
  have hRi : ∀ i j : n, R i j = R j i := fun i j ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hR j) i
  have htrY : Y.toMatrix.trace = ∑ i : n, (fun j ↦ R j i) ⬝ᵥ (fun j ↦ R j i) := by
    rw [← hRR, Matrix.trace_mul_comm R R]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hRi i j]
  have hinner : inner ℝ A Y = ∑ i : n, (fun j ↦ R j i) ⬝ᵥ (A.toMatrix *ᵥ fun j ↦ R j i) := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, ← hRR, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle A.toMatrix R R]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum, hRi]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htrY, hinner, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hc (fun j ↦ R j i)

/-- Every positive definite symmetric matrix on a finite type admits `0 < c` Rayleigh bound. -/
theorem exists_pos_rayleigh_of_posDef {n : Type*} [Fintype n] {A : Matrix.SymmFrobenius n}
    (hA : A.toMatrix.PosDef) :
    ∃ c > 0, ∀ v : n → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A.toMatrix *ᵥ v) := by
  classical
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    let q : EuclideanSpace ℝ n → ℝ := fun u ↦ u.ofLp ⬝ᵥ (A.toMatrix *ᵥ u.ofLp)
    have hq_cont : Continuous q := by
      simp only [q, dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j))
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn
      ⟨EuclideanSpace.single i₀ 1, by simp⟩ hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      rw [show u₀ = 0 by ext i; exact congrFun h0 i, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    refine ⟨q u₀, by simpa only [q, star_trivial] using hA.dotProduct_mulVec_pos hu₀_ne, fun v ↦ ?_⟩
    let w : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hvv : v ⬝ᵥ v = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [w, Real.norm_eq_abs, sq]
    by_cases hw : ‖w‖ = 0
    · simp [show v = 0 by ext i; exact congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hw)) i]
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      let u : EuclideanSpace ℝ n := ‖w‖⁻¹ • w
      have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw]
      have hle : q u₀ ≤ q u := hu₀_min hu_sph
      have hqu : q u = (‖w‖⁻¹) ^ 2 * (v ⬝ᵥ (A.toMatrix *ᵥ v)) := by
        change (‖w‖⁻¹ • v) ⬝ᵥ (A.toMatrix *ᵥ (‖w‖⁻¹ • v)) = _
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hmul := mul_le_mul_of_nonneg_right (hqu ▸ hle) (sq_nonneg ‖w‖)
      rw [show (‖w‖⁻¹) ^ 2 * (v ⬝ᵥ (A.toMatrix *ᵥ v)) * ‖w‖ ^ 2 = v ⬝ᵥ (A.toMatrix *ᵥ v) by
        field_simp [hw], ← hvv] at hmul; linarith
  · rw [not_nonempty_iff] at hne; exact ⟨1, zero_lt_one, fun v ↦ by simp [Subsingleton.elim v 0]⟩

/-- Block-diagonal Rayleigh lower bound for `firstMomentSymm S μ epsMu μ` at `t = μ`. -/
theorem rayleigh_firstMomentSymm_at_mean {m : ℕ} {S : Matrix.SymmFrobenius (Fin m)}
    (μ : EuclideanSpace ℝ (Fin m)) {c epsMu : ℝ}
    (hc : ∀ v : Fin m → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S.toMatrix *ᵥ v)) :
    ∀ w : Fin m ⊕ Unit → ℝ,
      min c epsMu * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((firstMomentSymm S μ epsMu μ).toMatrix *ᵥ w) := fun w ↦ by
  let v : Fin m → ℝ := fun i ↦ w (.inl i)
  have hww : w ⬝ᵥ w = v ⬝ᵥ v + w (.inr ()) ^ 2 := by simp [dotProduct, Fintype.sum_sum_type, v, sq]
  have hquad : w ⬝ᵥ ((firstMomentSymm S μ epsMu μ).toMatrix *ᵥ w) =
      v ⬝ᵥ (S.toMatrix *ᵥ v) + epsMu * w (.inr ()) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, toMatrix_firstMomentSymm_inl_inl,
      toMatrix_firstMomentSymm_inl_inr, toMatrix_firstMomentSymm_inr_inl,
      toMatrix_firstMomentSymm_inr_inr, sub_self, zero_mul, add_zero, Finset.sum_const_zero,
      zero_add, v]; ring
  have h1 : min c epsMu * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S.toMatrix *ᵥ v) :=
    (mul_le_mul_of_nonneg_right (min_le_left c epsMu)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))).trans (hc v)
  have h2 : min c epsMu * w (.inr ()) ^ 2 ≤ epsMu * w (.inr ()) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right c epsMu) (sq_nonneg _)
  rw [hww, mul_add, hquad]; linarith

/-- **Counterexample to un-repaired uniform dual boundedness when `μ` lies on the boundary of a
confidence set** (`m = 1`, `T = [0, 1]`, `μ = 0 ∈ ∂[0, 1/2]`, `S = 1 ≻ 0`, `epsMu = 1`,
`epsSigma = 1`). -/
theorem erratum_lemma1_unbounded_trace_on_boundary_mu :
    let eQuarter : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1 / 4
    let T : Set (EuclideanSpace ℝ (Fin 1)) := scaledUnitCube 1 1
    let S : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    let Xc : Fin 1 → C(EuclideanSpace ℝ (Fin 1), ℝ) := ![ContinuousMap.const _ 1]
    let ε : Fin 3 → ℝ := ![-1, 1, 1 / 2]
    let TSet : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := ![T, T, scaledUnitCube 1 (1 / 2)]
    ∃ Tc : Fin 3 → C(EuclideanSpace ℝ (Fin 1), ℝ),
      IsCompact T ∧ S.toMatrix.PosDef ∧ Tc 0 = ContinuousMap.const _ 1 ∧
      Tc 1 = ContinuousMap.const _ 1 ∧ 0 < Tc 2 eQuarter ∧
      (∀ i : Fin 3, i ≠ 0 → (0 < ε i → (0 : EuclideanSpace ℝ (Fin 1)) ∈ TSet i) ∧
        (ε i < 0 → (0 : EuclideanSpace ℝ (Fin 1)) ∉ TSet i)) ∧
      SatisfiesUrysohnApproxOn T ![1] ![T] Xc ε TSet Tc ∧
      ∀ M_bound : ℝ, ∃ (y : Fin 3 → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin 1 ⊕ Unit))
        (Y₂ : Matrix.SymmFrobenius (Fin 1)),
        IsContinuousDualFeasible T 0 ![1] Xc S 0 1 1 ε Tc y Y₁ Y₂ ∧
        M_bound < Y₁.toMatrix.trace ∧ M_bound < Y₂.toMatrix.trace ∧
        ¬ LipschitzOnWith (Real.toNNReal M_bound) (paperQuadPoly S 0 1 Y₁ Y₂) T ∧
        ¬ LipschitzOnWith (Real.toNNReal M_bound) (dualQuadPoly S 0 1 Y₁ Y₂) T := by
  intro eQuarter T S Xc ε TSet
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let bump : C(EuclideanSpace ℝ (Fin 1), ℝ) :=
    { toFun := fun t ↦ max 0 ((1 / 8 : ℝ) - |t.ofLp 0 - 1 / 4|)
      continuous_toFun := continuous_const.max
        (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs) }
  let Tc : Fin 3 → C(EuclideanSpace ℝ (Fin 1), ℝ) :=
    ![ContinuousMap.const _ 1, ContinuousMap.const _ 1, bump]
  have hSeq : S.toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hbump_le : ∀ t, bump t ≤ 1 / 8 := fun t ↦
    max_le (by norm_num) (by linarith [abs_nonneg (t.ofLp 0 - 1 / 4)])
  have h0T : (0 : EuclideanSpace ℝ (Fin 1)) ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by norm_num
  have h0Half : (0 : EuclideanSpace ℝ (Fin 1)) ∈ scaledUnitCube 1 (1 / 2) :=
    mem_scaledUnitCube_iff.mpr fun _ ↦ by norm_num
  have he1T : e1 ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by simp [e1]
  have hUry : SatisfiesUrysohnApproxOn T ![1] ![T] Xc ε TSet Tc := by
    refine ⟨fun j t ht ↦ ?_, fun i t ht ↦ ?_⟩
    · fin_cases j; change 1 * T.indicator 1 t ≤ 1 * 1; rw [Set.indicator_of_mem ht]; simp
    · fin_cases i
      · change signReal (-1) * 1 ≤ signReal (-1) * T.indicator 1 t
        rw [Set.indicator_of_mem ht]; simp
      · change signReal 1 * 1 ≤ signReal 1 * T.indicator 1 t; rw [Set.indicator_of_mem ht]; simp
      · change signReal (1 / 2) * bump t ≤
          signReal (1 / 2) * (scaledUnitCube 1 (1 / 2)).indicator 1 t
        rw [signReal_of_pos (by norm_num), one_mul, one_mul]
        by_cases htH : t ∈ scaledUnitCube 1 (1 / 2)
        · rw [Set.indicator_of_mem htH, Pi.one_apply]; exact (hbump_le t).trans (by norm_num)
        · rw [Set.indicator_of_notMem htH]
          have hnot0 : ¬ (0 ≤ t.ofLp 0 ∧ t.ofLp 0 ≤ 1 / 2) := fun h0 ↦
            htH (mem_scaledUnitCube_iff.mpr fun j ↦ by fin_cases j; exact h0)
          have hgt : 1 / 2 < t.ofLp 0 := by
            by_contra hle; exact hnot0 ⟨(mem_scaledUnitCube_iff.mp ht 0).1, not_lt.mp hle⟩
          have habs : 1 / 4 < |t.ofLp 0 - 1 / 4| := by rw [abs_of_pos (by linarith)]; linarith
          exact max_le le_rfl (by linarith)
  refine ⟨Tc, isCompact_hypercube _ _, hSeq ▸ Matrix.PosDef.one, rfl, rfl,
    by change 0 < max (0 : ℝ) ((1 / 8 : ℝ) - |eQuarter.ofLp 0 - 1 / 4|)
       rw [show eQuarter.ofLp 0 = 1 / 4 from rfl]; norm_num,
    fun i hi0 ↦ by
      fin_cases i
      · exact False.elim (hi0 rfl)
      · exact ⟨fun _ ↦ h0T, fun hlt ↦ by norm_num [ε] at hlt⟩
      · exact ⟨fun _ ↦ h0Half, fun hlt ↦ by norm_num [ε] at hlt⟩,
    hUry, fun M_bound ↦ ?_⟩
  let R : ℝ := max 1 (M_bound + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hR_gt : M_bound < R := lt_of_lt_of_le (lt_add_one M_bound) (le_max_right 1 _)
  let y : Fin 3 → ℝ := ![5 * R, 0, 14 * R]
  let Y₁ : Matrix.SymmFrobenius (Fin 1 ⊕ Unit) :=
    Matrix.SymmFrobenius.ofIsSymm (R • (1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ))
      (Matrix.isSymm_one.smul R)
  let Y₂ : Matrix.SymmFrobenius (Fin 1) :=
    Matrix.SymmFrobenius.ofIsSymm ((2 * R) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.isSymm_one.smul (2 * R))
  have htr₁ : Y₁.toMatrix.trace = 2 * R := by simp [Y₁, Matrix.trace]
  have htr₂ : Y₂.toMatrix.trace = 2 * R := by simp [Y₂, Matrix.trace]
  have hinner_SY₂ : inner ℝ S Y₂ = 2 * R := by rw [Matrix.SymmFrobenius.inner_eq_sum]; simp [S, Y₂]
  have hinner_M₁ : ∀ t, inner ℝ (quadBlockSymm S 0 1 t) Y₁ = 2 * R := fun t ↦ by
    rw [Matrix.SymmFrobenius.inner_eq_sum]; simp [Y₁, hSeq, Fintype.sum_sum_type, Matrix.one_apply]
    ring
  have hinner_M₂ : ∀ t, inner ℝ (Matrix.SymmFrobenius.outerSelf (t - 0)) Y₂ =
      2 * R * (t.ofLp 0) ^ 2 := fun t ↦ by
    rw [Matrix.SymmFrobenius.inner_eq_sum]; simp [Y₂, sq]; ring
  have hfeas : IsContinuousDualFeasible T 0 ![1] Xc S 0 1 1 ε Tc y Y₁ Y₂ := by
    refine ⟨Matrix.PosSemidef.one.smul hR_pos.le, Matrix.PosSemidef.one.smul (by positivity),
      fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i
      · exact mul_nonneg (by norm_num) hR_pos.le
      · exact le_rfl
      · exact mul_nonneg (by norm_num) hR_pos.le
    · rw [Fin.sum_univ_three, hinner_SY₂]
      change 0 ≤ (-1 : ℝ) * (5 * R) + 1 * 0 + (1 / 2) * (14 * R) - 1 * (2 * R); linarith
    · intro t _
      rw [dualContinuousFunc_def, dualQuadPoly_def, hinner_M₁ t, hinner_M₂ t,
        Fin.sum_univ_one, Fin.sum_univ_three]
      change 0 ≤ 1 * 1 + (-(2 * R) + 2 * R * (t.ofLp 0) ^ 2) -
        (signReal (-1) * 1 * (5 * R) + signReal 1 * 1 * 0 + signReal (1 / 2) * bump t * (14 * R))
      rw [signReal_of_neg (by norm_num), signReal_of_pos (by norm_num),
        signReal_of_pos (by norm_num)]
      linarith [show 0 ≤ 2 * R * (t.ofLp 0) ^ 2 by positivity,
        mul_le_mul_of_nonneg_right (hbump_le t) (by positivity : (0 : ℝ) ≤ 14 * R)]
  have hdist_01 : dist e1 0 = 1 := by
    rw [dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [EuclideanSpace.norm_sq_eq]; simp [e1])
  have hrefute : ∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ}, f e1 - f 0 = 2 * R →
      ¬ LipschitzOnWith (Real.toNNReal M_bound) f T := fun hdiff hlip ↦ by
    have hd := hlip.dist_le_mul e1 he1T 0 h0T
    rw [hdist_01, mul_one, Real.dist_eq, hdiff, abs_of_pos (by positivity)] at hd
    by_cases hM : 0 ≤ M_bound
    · rw [Real.coe_toNNReal _ hM] at hd; linarith
    · rw [Real.toNNReal_of_nonpos (not_le.mp hM).le] at hd; simp at hd; linarith
  refine ⟨y, Y₁, Y₂, hfeas, by linarith, by linarith, hrefute ?_, hrefute ?_⟩
  · rw [paperQuadPoly_def, paperQuadPoly_def, hinner_M₁, hinner_M₁, hinner_M₂, hinner_M₂]; simp [e1]
  · rw [dualQuadPoly_def, dualQuadPoly_def, hinner_M₁, hinner_M₁, hinner_M₂, hinner_M₂]; simp [e1]

/-- **Sharp repaired uniform dual trace bounds** for `IsContinuousDualFeasible`. -/
theorem trace_bounds_of_continuousDualFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {x : Fin k → ℝ}
    {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} (hμ : μ ∈ T) {c epsMu epsSigma : ℝ} (hc_pos : 0 < c)
    (hc : ∀ v : Fin m → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S.toMatrix *ᵥ v))
    (hepsMu : 0 < epsMu) (hepsSigma : 0 < epsSigma)
    {ε : I → ℝ} {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)}
    (hTc_mu : ∀ i : I, ε i ≤ signReal (ε i) * Tc i μ) {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hDual : IsContinuousDualFeasible T b x Xc S μ epsMu epsSigma ε Tc y Y₁ Y₂) :
    min c epsMu * Y₁.toMatrix.trace + epsSigma * c * Y₂.toMatrix.trace ≤
        (∑ j : Fin k, x j * Xc j μ) - b ∧
      Y₁.toMatrix.trace ≤ ((∑ j : Fin k, x j * Xc j μ) - b) / min c epsMu ∧
      Y₂.toMatrix.trace ≤ ((∑ j : Fin k, x j * Xc j μ) - b) / (epsSigma * c) := by
  obtain ⟨hY₁, hY₂, hy, hobj, hslack⟩ := hDual
  have hslack_mu := hslack μ hμ
  rw [dualContinuousFunc_def, dualQuadPoly_eq_moment_inner, posSecondMomentSymm_def, sub_self,
    Matrix.SymmFrobenius.outerSelf_zero, inner_zero_left, add_zero] at hslack_mu
  have hsum_y := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_right (hTc_mu i) (hy i)
  have hray₁ : min c epsMu * Y₁.toMatrix.trace ≤ inner ℝ (firstMomentSymm S μ epsMu μ) Y₁ :=
    mul_trace_le_inner_of_rayleigh hY₁ (rayleigh_firstMomentSymm_at_mean (epsMu := epsMu) μ hc)
  have hray₂_scaled : epsSigma * c * Y₂.toMatrix.trace ≤ epsSigma * inner ℝ S Y₂ := by
    linarith [mul_le_mul_of_nonneg_left (mul_trace_le_inner_of_rayleigh hY₂ hc) hepsSigma.le]
  have hcomb : min c epsMu * Y₁.toMatrix.trace + epsSigma * c * Y₂.toMatrix.trace ≤
      (∑ j : Fin k, x j * Xc j μ) - b := by linarith
  have hmin_pos : 0 < min c epsMu := lt_min hc_pos hepsMu
  have hec_pos : 0 < epsSigma * c := mul_pos hepsSigma hc_pos
  have htr₁_nn := mul_nonneg hmin_pos.le (norm_le_trace_of_mem_psdCone hY₁).1
  have htr₂_nn := mul_nonneg hec_pos.le (norm_le_trace_of_mem_psdCone hY₂).1
  exact ⟨hcomb, (le_div_iff₀ hmin_pos).mpr (by linarith), (le_div_iff₀ hec_pos).mpr (by linarith)⟩

/-- **Sharp repaired uniform Lipschitz theorem** across all `IsContinuousDualFeasible` solutions. -/
theorem uniform_lipschitz_of_continuousDualFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (hT : IsCompact T) {b : ℝ}
    (x : Fin k → ℝ) (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ))
    {S : Matrix.SymmFrobenius (Fin m)} (hS : S.toMatrix.PosDef)
    {μ : EuclideanSpace ℝ (Fin m)} (hμ : μ ∈ T) {epsMu epsSigma : ℝ}
    (hepsMu : 0 < epsMu) (hepsSigma : 0 < epsSigma)
    {ε : I → ℝ} {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)}
    (hTc_mu : ∀ i : I, ε i ≤ signReal (ε i) * Tc i μ) :
    ∃ L ≥ 0, ∀ (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
      (Y₂ : Matrix.SymmFrobenius (Fin m)),
      IsContinuousDualFeasible T b x Xc S μ epsMu epsSigma ε Tc y Y₁ Y₂ →
      LipschitzOnWith (Real.toNNReal L) (paperQuadPoly S μ epsMu Y₁ Y₂) T ∧
        LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂) T := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_rayleigh_of_posDef hS
  obtain ⟨R_ball, hR_ball⟩ := hT.isBounded.subset_closedBall μ
  let B : ℝ := max R_ball 0
  have hB_nn : 0 ≤ B := le_max_right R_ball 0
  have hcoord_T : ∀ t ∈ T, ∀ j : Fin m, |t.ofLp j - μ.ofLp j| ≤ B := fun t ht j ↦ by
    have hnorm : ‖t - μ‖ ≤ B := (mem_closedBall_iff_norm.mp (hR_ball ht)).trans (le_max_left _ _)
    have hsq : |t.ofLp j - μ.ofLp j| ^ 2 ≤ ‖t - μ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, show |t.ofLp j - μ.ofLp j| ^ 2 = ‖(t - μ).ofLp j‖ ^ 2 by
        rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]]
      exact Finset.single_le_sum (f := fun i : Fin m ↦ ‖(t - μ).ofLp i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq).trans hnorm
  let K : ℝ := max (0 : ℝ) ((∑ j : Fin k, x j * Xc j μ) - b)
  let tr₁_max : ℝ := K / min c epsMu
  let tr₂_max : ℝ := K / (epsSigma * c)
  let L : ℝ := 2 * tr₁_max + B * tr₂_max * (2 * Real.sqrt (m : ℝ))
  have hK_nn : 0 ≤ K := le_max_left 0 _
  have hmin_pos : 0 < min c epsMu := lt_min hc_pos hepsMu
  have hec_pos : 0 < epsSigma * c := mul_pos hepsSigma hc_pos
  have hL_nn : 0 ≤ L := by dsimp only [L, tr₁_max, tr₂_max]; positivity
  refine ⟨L, hL_nn, fun y Y₁ Y₂ hDual ↦ ?_⟩
  obtain ⟨-, htr₁_ub, htr₂_ub⟩ :=
    trace_bounds_of_continuousDualFeasible hμ hc_pos hc hepsMu hepsSigma hTc_mu hDual
  have htr₁_le := htr₁_ub.trans (div_le_div_of_nonneg_right (le_max_right 0 _) hmin_pos.le)
  have htr₂_le := htr₂_ub.trans (div_le_div_of_nonneg_right (le_max_right 0 _) hec_pos.le)
  obtain ⟨hY₁, hY₂, -⟩ := hDual
  have hgen_le : generalQuadLipConst B Y₁ Y₂ ≤ L := by
    rw [generalQuadLipConst_def]; dsimp only [L]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr₂_le hB_nn)
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (m : ℝ))]
  have hgen_nn : 0 ≤ generalQuadLipConst B Y₁ Y₂ := by
    obtain ⟨ht1, -⟩ := norm_le_trace_of_mem_psdCone hY₁
    obtain ⟨ht2, -⟩ := norm_le_trace_of_mem_psdCone hY₂
    rw [generalQuadLipConst_def]; positivity
  let vB : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ B
  have hshift_lip := lipschitzOnWith_quadPoly_general (2 * B) B S vB epsMu hY₁ hY₂
    (fun s hs j ↦ abs_le.mpr ⟨by linarith [(hs j).1, show vB.ofLp j = B from rfl],
      by linarith [(hs j).2, show vB.ofLp j = B from rfl]⟩)
  have hmap_T : ∀ t ∈ T, t - μ + vB ∈
      {s : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ s.ofLp j ∧ s.ofLp j ≤ 2 * B} := fun t ht j ↦ by
    have hcj := abs_le.mp (hcoord_T t ht j)
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
      show vB.ofLp j = B from rfl]; exact ⟨by linarith, by linarith⟩
  have hdist_shift : ∀ t₁ t₂ : EuclideanSpace ℝ (Fin m),
      dist (t₁ - μ + vB) (t₂ - μ + vB) = dist t₁ t₂ := fun t₁ t₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show (t₁ - μ + vB) - (t₂ - μ + vB) = t₁ - t₂ by abel]
  have hp_shift : ∀ t, paperQuadPoly S vB epsMu Y₁ Y₂ (t - μ + vB) =
      paperQuadPoly S μ epsMu Y₁ Y₂ t := fun t ↦ by
    have hsub : t - μ + vB - vB = t - μ := by abel
    have hq : quadBlockSymm S vB epsMu (t - μ + vB) = quadBlockSymm S μ epsMu t := by
      ext (i | ⟨⟨⟩⟩) (j | ⟨⟨⟩⟩) <;> simp [hsub]
    rw [paperQuadPoly_def, paperQuadPoly_def, hq, hsub]
  have hd_shift : ∀ t, dualQuadPoly S vB epsMu Y₁ Y₂ (t - μ + vB) =
      dualQuadPoly S μ epsMu Y₁ Y₂ t := fun t ↦ by
    have hsub : t - μ + vB - vB = t - μ := by abel
    have hq : quadBlockSymm S vB epsMu (t - μ + vB) = quadBlockSymm S μ epsMu t := by
      ext (i | ⟨⟨⟩⟩) (j | ⟨⟨⟩⟩) <;> simp [hsub]
    rw [dualQuadPoly_def, dualQuadPoly_def, hq, hsub]
  refine ⟨LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_,
    LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · have hd := hshift_lip.1.dist_le_mul (t₁ - μ + vB) (hmap_T t₁ ht₁) (t₂ - μ + vB) (hmap_T t₂ ht₂)
    rw [hp_shift t₁, hp_shift t₂, hdist_shift t₁ t₂, Real.coe_toNNReal _ hgen_nn] at hd
    rw [Real.coe_toNNReal _ hL_nn]; exact hd.trans (mul_le_mul_of_nonneg_right hgen_le dist_nonneg)
  · have hd := hshift_lip.2.dist_le_mul (t₁ - μ + vB) (hmap_T t₁ ht₁) (t₂ - μ + vB) (hmap_T t₂ ht₂)
    rw [hd_shift t₁, hd_shift t₂, hdist_shift t₁ t₂, Real.coe_toNNReal _ hgen_nn] at hd
    rw [Real.coe_toNNReal _ hL_nn]; exact hd.trans (mul_le_mul_of_nonneg_right hgen_le dist_nonneg)

/-! ### 2. Discretized Inner Approximation and Sign / Level-Set Counterexamples -/

/-- Unweighted indicator jump height defining the unweighted level sets `L_h`. -/
def paperLevelVal {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ j : Fin k, x j * (X j).indicator 1 t) - ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t

lemma paperLevelVal_def {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (t : EuclideanSpace ℝ (Fin m)) :
    paperLevelVal x X ε TSet t =
      (∑ j : Fin k, x j * (X j).indicator 1 t) -
        ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t := rfl

/-- Multiplier-weighted indicator jump height appearing in `trueDualFunc`. -/
def weightedJumpVal {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (y : I → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ j : Fin k, x j * (X j).indicator 1 t) -
    ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t * y i

lemma weightedJumpVal_def {m k : ℕ} {I : Type*} [Fintype I] (x : Fin k → ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (y : I → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) :
    weightedJumpVal x X ε TSet y t =
      (∑ j : Fin k, x j * (X j).indicator 1 t) -
        ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t * y i := rfl

/-- Decomposition `trueDualFunc = weightedJumpVal + dualQuadPoly`. -/
theorem trueDualFunc_eq_weightedJumpVal_add {m k : ℕ} {I : Type*} [Fintype I]
    (x : Fin k → ℝ) (X : Fin k → Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    (ε : I → ℝ) (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) :
    trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t =
      weightedJumpVal x X ε TSet y t + dualQuadPoly S μ epsMu Y₁ Y₂ t := by
  rw [trueDualFunc_def, weightedJumpVal_def]; ring

/-- Equal indicator memberships across `X` and `TSet` imply equal `weightedJumpVal`. -/
theorem weightedJumpVal_eq_of_same_indicators {m k : ℕ} {I : Type*} [Fintype I]
    {x : Fin k → ℝ} {X : Fin k → Set (EuclideanSpace ℝ (Fin m))}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} (y : I → ℝ)
    {t tBar : EuclideanSpace ℝ (Fin m)}
    (hX : ∀ j : Fin k, t ∈ X j ↔ tBar ∈ X j) (hTSet : ∀ i : I, t ∈ TSet i ↔ tBar ∈ TSet i) :
    weightedJumpVal x X ε TSet y t = weightedJumpVal x X ε TSet y tBar := by
  rw [weightedJumpVal_def, weightedJumpVal_def]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : t ∈ X j
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem ((hX j).mp hj), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem (mt (hX j).mpr hj)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : t ∈ TSet i
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem ((hTSet i).mp hi), Pi.one_apply,
        Pi.one_apply]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem (mt (hTSet i).mpr hi)]

/-- **Counterexample to using the Lipschitz constant of `paperQuadPoly` instead of `dualQuadPoly`
in the discretized inner approximation** (`m = 1`, `T = [0, 2]`, `δ = 2`, `L = 2`, `I = Empty`). -/
theorem erratum_lemma2_paperQuadPoly_sign_mismatch :
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let T : Set (EuclideanSpace ℝ (Fin 1)) := scaledUnitCube 1 2
    let S : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    let x : Fin 2 → ℝ := ![10, -2]
    let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := ![{0}, T]
    ∃ (Xc : Fin 2 → C(EuclideanSpace ℝ (Fin 1), ℝ))
      (Y₁ : Matrix.SymmFrobenius (Fin 1 ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin 1)),
      Y₁ ∈ ProperCone.psdCone (Fin 1 ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin 1) ∧
      SatisfiesUrysohnApproxOn T x X Xc Empty.elim Empty.elim Empty.elim ∧
      LipschitzOnWith (Real.toNNReal 2) (paperQuadPoly S 0 1 Y₁ Y₂) T ∧
      (∀ t ∈ T, ∃ tBar ∈ cubeGridFinset 1 1 2, tBar ∈ T ∧ ‖t - tBar‖ ≤ 2 * Real.sqrt (1 : ℝ) ∧
        paperLevelVal x X Empty.elim Empty.elim t =
          paperLevelVal x X Empty.elim Empty.elim tBar) ∧
      (∀ tBar ∈ cubeGridFinset 1 1 2,
        0 ≤ trueDualFunc x X S 0 1 Empty.elim Empty.elim Empty.elim Y₁ Y₂ tBar -
          2 * 2 * Real.sqrt (1 : ℝ)) ∧
      e1 ∈ T ∧ dualContinuousFunc x Xc S 0 1 Empty.elim Empty.elim Empty.elim Y₁ Y₂ e1 < 0 ∧
      trueDualFunc x X S 0 1 Empty.elim Empty.elim Empty.elim Y₁ Y₂ e1 < 0 := by
  intro e1 T S x X
  let e2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2
  let w : EuclideanSpace ℝ (Fin 1 ⊕ Unit) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)))
  let Y₁ : Matrix.SymmFrobenius (Fin 1 ⊕ Unit) := Matrix.SymmFrobenius.outerSelf w
  let Y₂ : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
  let tent0 : C(EuclideanSpace ℝ (Fin 1), ℝ) :=
    { toFun := fun t ↦ max 0 (1 - 2 * t.ofLp 0)
      continuous_toFun := continuous_const.max
        (continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0))) }
  let Xc : Fin 2 → C(EuclideanSpace ℝ (Fin 1), ℝ) := ![tent0, ContinuousMap.const _ 1]
  have hSeq : S.toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hinner₁ : ∀ t, inner ℝ (quadBlockSymm S 0 1 t) Y₁ = 2 - 2 * t.ofLp 0 := fun t ↦ by
    rw [Matrix.SymmFrobenius.inner_outerSelf_right]
    simp only [w, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
      toMatrix_quadBlockSymm_inl_inl, toMatrix_quadBlockSymm_inl_inr,
      toMatrix_quadBlockSymm_inr_inl, toMatrix_quadBlockSymm_inr_inr, hSeq, Matrix.one_apply_eq,
      sub_zero]; ring
  have hinner₂ : ∀ t, inner ℝ (Matrix.SymmFrobenius.outerSelf (t - 0)) Y₂ =
      (t.ofLp 0) ^ 2 := fun t ↦ by rw [Matrix.SymmFrobenius.inner_eq_sum]; simp [Y₂, sq]
  have hp_val : ∀ t, paperQuadPoly S 0 1 Y₁ Y₂ t = (t.ofLp 0 - 1) ^ 2 + 1 := fun t ↦ by
    rw [paperQuadPoly_def, hinner₁ t, hinner₂ t]; ring
  have hd_val : ∀ t, dualQuadPoly S 0 1 Y₁ Y₂ t = (t.ofLp 0) ^ 2 + 2 * t.ofLp 0 - 2 := fun t ↦ by
    rw [dualQuadPoly_def, hinner₁ t, hinner₂ t]; ring
  have hUry : SatisfiesUrysohnApproxOn T x X Xc Empty.elim Empty.elim Empty.elim := by
    refine ⟨fun j t ht ↦ ?_, fun i ↦ Empty.elim i⟩
    fin_cases j
    · change 10 * ({0} : Set (EuclideanSpace ℝ (Fin 1))).indicator 1 t ≤
        10 * max 0 (1 - 2 * t.ofLp 0)
      by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [Set.indicator_of_notMem ht0, mul_zero]; exact mul_nonneg (by norm_num) (le_max_left 0 _)
    · change (-2 : ℝ) * T.indicator 1 t ≤ (-2 : ℝ) * 1; rw [Set.indicator_of_mem ht]; simp
  have hlip_paper : LipschitzOnWith (Real.toNNReal 2) (paperQuadPoly S 0 1 Y₁ Y₂) T := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.coe_toNNReal 2 (by norm_num), Real.dist_eq, hp_val t₁, hp_val t₂]
    have ht₁b := mem_scaledUnitCube_iff.mp ht₁ 0
    have ht₂b := mem_scaledUnitCube_iff.mp ht₂ 0
    have h1 : |t₁.ofLp 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht₁b.1], by linarith [ht₁b.2]⟩
    have h2 : |t₂.ofLp 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht₂b.1], by linarith [ht₂b.2]⟩
    have hdist_eq : dist t₁ t₂ = |t₁.ofLp 0 - t₂.ofLp 0| := by
      rw [dist_eq_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
        (by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs])
    rw [hdist_eq, show ((t₁.ofLp 0 - 1) ^ 2 + 1) - ((t₂.ofLp 0 - 1) ^ 2 + 1) =
        (t₁.ofLp 0 - t₂.ofLp 0) * ((t₁.ofLp 0 - 1) + (t₂.ofLp 0 - 1)) by ring,
      abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have h0_grid : (0 : EuclideanSpace ℝ (Fin 1)) ∈ cubeGridFinset 1 1 2 :=
    mem_cubeGridFinset_iff_exists_gridPoint.mpr ⟨fun _ ↦ 0, by ext j; fin_cases j; simp⟩
  have he2_grid : e2 ∈ cubeGridFinset 1 1 2 :=
    mem_cubeGridFinset_iff_exists_gridPoint.mpr ⟨fun _ ↦ 1, by ext j; fin_cases j; simp [e2]⟩
  have h0_T : (0 : EuclideanSpace ℝ (Fin 1)) ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by norm_num
  have he2_T : e2 ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by simp [e2]
  have he2_ne0 : e2 ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [e2] at h0
  have he1_T : e1 ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by simp [e1]
  refine ⟨Xc, Y₁, Y₂, ProperCone.outerSelf_mem_psdCone w, ProperCone.symmSingle_self_mem_psdCone 0,
    hUry, hlip_paper, ?_, ?_, he1_T, ?_, ?_⟩
  · intro t ht; rw [Real.sqrt_one, mul_one]
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨0, h0_grid, h0_T, by simp, rfl⟩
    · refine ⟨e2, he2_grid, he2_T, ?_, ?_⟩
      · have htb := mem_scaledUnitCube_iff.mp ht 0
        have habs : |t.ofLp 0 - e2.ofLp 0| ≤ 2 :=
          abs_le.mpr ⟨by change -2 ≤ t.ofLp 0 - 2; linarith [htb.1],
            by change t.ofLp 0 - 2 ≤ 2; linarith [htb.2]⟩
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply,
            Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      · rw [paperLevelVal_def, paperLevelVal_def, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [x, X, ht0, he2_ne0, ht, he2_T]
  · intro tBar htBar; rw [Real.sqrt_one, mul_one]
    obtain ⟨idx, rfl⟩ := mem_cubeGridFinset_iff_exists_gridPoint.mp htBar
    rcases (Fin.forall_fin_two (p := fun r ↦ r = 0 ∨ r = 1)).mpr ⟨.inl rfl, .inr rfl⟩ (idx 0) with
      h0 | h1
    · rw [show gridPoint 1 1 2 idx = 0 by ext j; fin_cases j; simp [h0],
        trueDualFunc_def, hd_val 0, Fin.sum_univ_two]; simp [x, X, h0_T]; norm_num
    · rw [show gridPoint 1 1 2 idx = e2 by ext j; fin_cases j; simp [h1, e2],
        trueDualFunc_def, hd_val e2, Fin.sum_univ_two]
      simp [x, X, he2_ne0, he2_T, show e2.ofLp 0 = 2 from rfl]; norm_num
  · rw [dualContinuousFunc_def, hd_val e1, Fin.sum_univ_two]
    change (10 * max 0 (1 - 2 * e1.ofLp 0) + (-2 : ℝ) * 1) +
      ((e1.ofLp 0) ^ 2 + 2 * e1.ofLp 0 - 2) - 0 < 0
    rw [show e1.ofLp 0 = 1 from rfl]; norm_num
  · have he1_ne0 : e1 ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [e1] at h0
    rw [trueDualFunc_def, hd_val e1, Fin.sum_univ_two]
    simp [x, X, he1_ne0, he1_T, show e1.ofLp 0 = 1 from rfl]

/-- **Counterexample to omitting the dual multipliers `y_i` from the level-set definition**
(`m = 1`, `T = [0, 1]`, `δ = 1`, `Y₁ = 0`, `Y₂ = 0`, constant `paperLevelVal = 2`). -/
theorem erratum_lemma2_unweighted_levelSet_mismatch :
    let eHalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1 / 2
    let T : Set (EuclideanSpace ℝ (Fin 1)) := scaledUnitCube 1 1
    let openMid : Set (EuclideanSpace ℝ (Fin 1)) := {t | 0 < t.ofLp 0 ∧ t.ofLp 0 < 1}
    let S : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    let x : Fin 2 → ℝ := ![1, 2]
    let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := ![openMid, T]
    let Xc : Fin 2 → C(EuclideanSpace ℝ (Fin 1), ℝ) :=
      ![ContinuousMap.const _ 1, ContinuousMap.const _ 1]
    let ε : Fin 1 → ℝ := ![1 / 2]
    let TSet : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := ![openMid]
    let y : Fin 1 → ℝ := ![10]
    ∃ Tc : Fin 1 → C(EuclideanSpace ℝ (Fin 1), ℝ),
      (∀ i, 0 ≤ y i) ∧ SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc ∧
      LipschitzOnWith (Real.toNNReal 1) (dualQuadPoly S 0 1 0 0) T ∧
      (∀ t ∈ T, ∃ tBar ∈ cubeGridFinset 1 1 1, tBar ∈ T ∧ ‖t - tBar‖ ≤ 1 * Real.sqrt (1 : ℝ) ∧
        paperLevelVal x X ε TSet t = paperLevelVal x X ε TSet tBar) ∧
      (∀ tBar ∈ cubeGridFinset 1 1 1,
        0 ≤ trueDualFunc x X S 0 1 ε TSet y 0 0 tBar - 1 * 1 * Real.sqrt (1 : ℝ)) ∧
      eHalf ∈ T ∧ dualContinuousFunc x Xc S 0 1 ε Tc y 0 0 eHalf < 0 ∧
      trueDualFunc x X S 0 1 ε TSet y 0 0 eHalf < 0 := by
  intro eHalf T openMid S x X Xc ε TSet y
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let midBump : C(EuclideanSpace ℝ (Fin 1), ℝ) :=
    { toFun := fun t ↦ max 0 (1 - 4 * |t.ofLp 0 - 1 / 2|)
      continuous_toFun := continuous_const.max (continuous_const.sub
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs)) }
  let Tc : Fin 1 → C(EuclideanSpace ℝ (Fin 1), ℝ) := ![midBump]
  have hd0 : ∀ t, dualQuadPoly S 0 1 0 0 t = 0 := fun t ↦ by
    rw [dualQuadPoly_def, inner_zero_right, inner_zero_right]; ring
  have hlevel_const : ∀ t ∈ T, paperLevelVal x X ε TSet t = 2 := fun t ht ↦ by
    rw [paperLevelVal_def, Fin.sum_univ_two, Fin.sum_univ_one]
    change (1 * openMid.indicator 1 t + 2 * T.indicator 1 t) -
      signReal (1 / 2) * openMid.indicator 1 t = 2
    rw [signReal_of_pos (by norm_num), Set.indicator_of_mem ht]; simp
  have hUry : SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc := by
    refine ⟨fun j t ht ↦ ?_, fun i t _ ↦ ?_⟩
    · fin_cases j
      · change 1 * openMid.indicator 1 t ≤ 1 * 1; by_cases hm : t ∈ openMid <;> simp [hm]
      · change 2 * T.indicator 1 t ≤ 2 * 1; rw [Set.indicator_of_mem ht]; simp
    · fin_cases i
      change signReal (1 / 2) * midBump t ≤ signReal (1 / 2) * openMid.indicator 1 t
      rw [signReal_of_pos (by norm_num), one_mul, one_mul]
      by_cases hm : t ∈ openMid
      · rw [Set.indicator_of_mem hm, Pi.one_apply]
        exact max_le zero_le_one (by linarith [abs_nonneg (t.ofLp 0 - 1 / 2)])
      · rw [Set.indicator_of_notMem hm]
        have habs : 1 / 2 ≤ |t.ofLp 0 - 1 / 2| := by
          by_contra hlt; have hb := abs_lt.mp (not_le.mp hlt); exact hm ⟨by linarith, by linarith⟩
        exact max_le le_rfl (by linarith)
  have h0_grid : (0 : EuclideanSpace ℝ (Fin 1)) ∈ cubeGridFinset 1 1 1 :=
    mem_cubeGridFinset_iff_exists_gridPoint.mpr ⟨fun _ ↦ 0, by ext j; fin_cases j; simp⟩
  have h0_T : (0 : EuclideanSpace ℝ (Fin 1)) ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by norm_num
  have hh_T : eHalf ∈ T := mem_scaledUnitCube_iff.mpr fun _ ↦ by simp [eHalf]; norm_num
  refine ⟨Tc, fun i ↦ by fin_cases i; norm_num [y], hUry,
    LipschitzOnWith.of_dist_le_mul fun t₁ _ t₂ _ ↦ by rw [hd0 t₁, hd0 t₂]; simp, ?_, ?_, hh_T, ?_,
    ?_⟩
  · intro t ht
    refine ⟨0, h0_grid, h0_T, ?_, by rw [hlevel_const t ht, hlevel_const 0 h0_T]⟩
    rw [Real.sqrt_one, mul_one, sub_zero]
    have htb := mem_scaledUnitCube_iff.mp ht 0
    exact (sq_le_sq₀ (norm_nonneg t) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, abs_of_nonneg htb.1]
      exact pow_le_pow_left₀ htb.1 htb.2 2
  · intro tBar htBar; rw [Real.sqrt_one, mul_one, mul_one]
    obtain ⟨idx, rfl⟩ := mem_cubeGridFinset_iff_exists_gridPoint.mp htBar
    rcases (Fin.forall_fin_two (p := fun r ↦ r = 0 ∨ r = 1)).mpr ⟨.inl rfl, .inr rfl⟩ (idx 0) with
      h0 | h1
    · rw [show gridPoint 1 1 1 idx = 0 by ext j; fin_cases j; simp [h0],
        trueDualFunc_def, hd0 0, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [x, X, TSet, y, show (0 : EuclideanSpace ℝ (Fin 1)) ∉ openMid by simp [openMid], h0_T]
    · rw [show gridPoint 1 1 1 idx = e1 by ext j; fin_cases j; simp [h1, e1],
        trueDualFunc_def, hd0 e1, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [x, X, TSet, y, show e1 ∉ openMid by simp [openMid, e1],
        show e1 ∈ T from mem_scaledUnitCube_iff.mpr fun _ ↦ by simp [e1]]
  · rw [dualContinuousFunc_def, hd0 eHalf, Fin.sum_univ_two, Fin.sum_univ_one]
    change (1 * 1 + 2 * 1) + 0 - signReal (1 / 2) * max 0 (1 - 4 * |eHalf.ofLp 0 - 1 / 2|) * 10 < 0
    rw [signReal_of_pos (by norm_num), show eHalf.ofLp 0 = 1 / 2 from rfl]; norm_num
  · have hh_open : eHalf ∈ openMid := by change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1; norm_num
    rw [trueDualFunc_def, hd0 eHalf, Fin.sum_univ_two, Fin.sum_univ_one]
    change (1 * openMid.indicator 1 eHalf + 2 * T.indicator 1 eHalf) + 0 -
      signReal (1 / 2) * openMid.indicator 1 eHalf * 10 < 0
    rw [signReal_of_pos (by norm_num), Set.indicator_of_mem hh_open, Set.indicator_of_mem hh_T]
    norm_num

/-- **Sharp repaired discretized inner approximation (exact-indicator form)**. -/
theorem trueDualFunc_nonneg_of_grid {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (T_N : Finset (EuclideanSpace ℝ (Fin m)))
    {x : Fin k → ℝ} {X : Fin k → Set (EuclideanSpace ℝ (Fin m))}
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)} {L δ : ℝ}
    (hL : 0 ≤ L) (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂) T)
    (hGrid : ∀ t ∈ T, ∃ tBar ∈ T_N, tBar ∈ T ∧ ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      weightedJumpVal x X ε TSet y tBar ≤ weightedJumpVal x X ε TSet y t)
    (hDisc : ∀ tBar ∈ T_N,
      0 ≤ trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ tBar - L * δ * Real.sqrt (m : ℝ)) :
    ∀ t ∈ T, 0 ≤ trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ t := fun t ht ↦ by
  obtain ⟨tBar, htBar_N, htBar_T, hnorm, hjump⟩ := hGrid t ht
  have hd := hlip.dist_le_mul t ht tBar htBar_T
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm] at hd
  have hdisc_bar := hDisc tBar htBar_N
  rw [trueDualFunc_eq_weightedJumpVal_add] at hdisc_bar ⊢
  linarith [(abs_le.mp hd).1, mul_le_mul_of_nonneg_left hnorm hL]

/-- **Sharp repaired discretized inner approximation (continuous Urysohn form)**. -/
theorem dualContinuousFunc_nonneg_of_grid {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (T_N : Finset (EuclideanSpace ℝ (Fin m)))
    {x : Fin k → ℝ} {X : Fin k → Set (EuclideanSpace ℝ (Fin m))}
    {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu : ℝ} {ε : I → ℝ}
    {TSet : I → Set (EuclideanSpace ℝ (Fin m))} {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)}
    {y : I → ℝ} {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hUry : SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc) (hy : ∀ i, 0 ≤ y i) {L δ : ℝ}
    (hL : 0 ≤ L) (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂) T)
    (hGrid : ∀ t ∈ T, ∃ tBar ∈ T_N, tBar ∈ T ∧ ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      weightedJumpVal x X ε TSet y tBar ≤ weightedJumpVal x X ε TSet y t)
    (hDisc : ∀ tBar ∈ T_N,
      0 ≤ trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ tBar - L * δ * Real.sqrt (m : ℝ)) :
    ∀ t ∈ T, 0 ≤ dualContinuousFunc x Xc S μ epsMu ε Tc y Y₁ Y₂ t := fun t ht ↦
  (trueDualFunc_nonneg_of_grid T_N hL hlip hGrid hDisc t ht).trans
    (trueDualFunc_le_dualContinuousFunc_of_mem hUry hy ht)

/-! ### 3. Case 1 Tractable Semidefinite Safe Approximation -/

/-- Feasibility of `(x, y, Y₁, Y₂)` for the Case 1 continuous semi-infinite program. -/
def IsCase1SIPFeasible {m k : ℕ} {I : Type*} [Fintype I] (C : Set (Fin k → ℝ))
    (T : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)) (x : Fin k → ℝ) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : Prop :=
  x ∈ C ∧ IsContinuousDualFeasible T b x Xc S μ epsMu epsSigma ε Tc y Y₁ Y₂

lemma isCase1SIPFeasible_def {m k : ℕ} {I : Type*} [Fintype I] (C : Set (Fin k → ℝ))
    (T : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)) (x : Fin k → ℝ) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    IsCase1SIPFeasible C T b Xc S μ epsMu epsSigma ε Tc x y Y₁ Y₂ =
      (x ∈ C ∧ IsContinuousDualFeasible T b x Xc S μ epsMu epsSigma ε Tc y Y₁ Y₂) := rfl

/-- Feasibility of `(x, y, Y₁, Y₂)` for the Case 1 discretized semidefinite safe approximation. -/
def IsCase1SDPFeasible {m k : ℕ} {I : Type*} [Fintype I] (C : Set (Fin k → ℝ))
    (T_N : Finset (EuclideanSpace ℝ (Fin m))) (b L δ : ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (x : Fin k → ℝ) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : Prop :=
  x ∈ C ∧ Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
    (∀ i : I, 0 ≤ y i) ∧ b ≤ (∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂ ∧
    ∀ tBar ∈ T_N, 0 ≤ trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ tBar - L * δ * Real.sqrt (m : ℝ)

lemma isCase1SDPFeasible_def {m k : ℕ} {I : Type*} [Fintype I] (C : Set (Fin k → ℝ))
    (T_N : Finset (EuclideanSpace ℝ (Fin m))) (b L δ : ℝ)
    (X : Fin k → Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (x : Fin k → ℝ) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    IsCase1SDPFeasible C T_N b L δ X S μ epsMu epsSigma ε TSet x y Y₁ Y₂ =
      (x ∈ C ∧ Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
        (∀ i : I, 0 ≤ y i) ∧ b ≤ (∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂ ∧
        ∀ tBar ∈ T_N,
          0 ≤ trueDualFunc x X S μ epsMu ε TSet y Y₁ Y₂ tBar - L * δ * Real.sqrt (m : ℝ)) := rfl

/-- **Case 1 tractable SDP safe approximation (semi-infinite dual form)**. -/
theorem isCase1SIPFeasible_of_isCase1SDPFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {C : Set (Fin k → ℝ)} {T : Set (EuclideanSpace ℝ (Fin m))}
    (T_N : Finset (EuclideanSpace ℝ (Fin m))) {b L δ : ℝ}
    {X : Fin k → Set (EuclideanSpace ℝ (Fin m))} {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)}
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))}
    {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)} {x : Fin k → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hUry : SatisfiesUrysohnApproxOn T x X Xc ε TSet Tc) (hL : 0 ≤ L)
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂) T)
    (hGrid : ∀ t ∈ T, ∃ tBar ∈ T_N, tBar ∈ T ∧ ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      weightedJumpVal x X ε TSet y tBar ≤ weightedJumpVal x X ε TSet y t)
    (hSDP : IsCase1SDPFeasible C T_N b L δ X S μ epsMu epsSigma ε TSet x y Y₁ Y₂) :
    IsCase1SIPFeasible C T b Xc S μ epsMu epsSigma ε Tc x y Y₁ Y₂ :=
  ⟨hSDP.1, hSDP.2.1, hSDP.2.2.1, hSDP.2.2.2.1, hSDP.2.2.2.2.1,
    dualContinuousFunc_nonneg_of_grid T_N hUry hSDP.2.2.2.1 hL hlip hGrid hSDP.2.2.2.2.2⟩

/-- **Case 1 end-to-end DRO safe approximation** over `momentConfidenceAmbigSet`. -/
theorem isCase1Feasible_of_isCase1SDPFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {C : Set (Fin k → ℝ)} {T : Set (EuclideanSpace ℝ (Fin m))}
    (T_N : Finset (EuclideanSpace ℝ (Fin m))) {b L δ : ℝ}
    {X : Fin k → Set (EuclideanSpace ℝ (Fin m))} (hX : ∀ j, MeasurableSet (X j))
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} (hTSet : ∀ i, MeasurableSet (TSet i))
    {x : Fin k → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)} (hL : 0 ≤ L)
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂) T)
    (hGrid : ∀ t ∈ T, ∃ tBar ∈ T_N, tBar ∈ T ∧ ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      weightedJumpVal x X ε TSet y tBar ≤ weightedJumpVal x X ε TSet y t)
    (hSDP : IsCase1SDPFeasible C T_N b L δ X S μ epsMu epsSigma ε TSet x y Y₁ Y₂) :
    IsCase1Feasible C b (momentConfidenceAmbigSet T S μ epsMu epsSigma ε TSet) X x :=
  ⟨hSDP.1, isSimpleDROFeasible_of_isTrueDualFeasible hX hTSet ⟨hSDP.2.1, hSDP.2.2.1,
    hSDP.2.2.2.1, hSDP.2.2.2.2.1, trueDualFunc_nonneg_of_grid T_N hL hlip hGrid hSDP.2.2.2.2.2⟩⟩

/-! ### 4. Case 2 Tractable Mixed-Integer Semidefinite Safe Approximation -/

/-- Feasibility of `(xMinus, xPlus, y, Y₁, Y₂)` for the Case 2 continuous semi-infinite program. -/
def IsCase2SIPFeasible {m k : ℕ} {I : Type*} [Fintype I]
    (C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m))))
    (T : Set (EuclideanSpace ℝ (Fin m))) (b : ℝ) (x : Fin k → ℝ)
    (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (ε : I → ℝ)
    (Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)) (xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m))
    (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
    (Y₂ : Matrix.SymmFrobenius (Fin m)) : Prop :=
  (xMinus, xPlus) ∈ C ∧ IsContinuousDualFeasible T b x Xc S μ epsMu epsSigma ε Tc y Y₁ Y₂

/-- Feasibility of `(xMinus, xPlus, bTilde, deltaMinus, deltaPlus, y, Y₁, Y₂)` for the Case 2
mixed-integer semidefinite safe approximation on `[0, N * δ]^m`. -/
def IsCase2MISDPFeasible {m k : ℕ} {I : Type*} [Fintype I]
    (C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m))))
    (N : ℕ) (b L δ : ℝ) (x : Fin k → ℝ) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ) (ε : I → ℝ)
    (TSet : I → Set (EuclideanSpace ℝ (Fin m))) (xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m))
    (bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ)
    (deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : Prop :=
  (xMinus, xPlus) ∈ C ∧ Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
    (∀ i : I, 0 ≤ y i) ∧ b ≤ (∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂ ∧
    (∀ tBar ∈ cubeGridFinset m N δ,
      0 ≤ (∑ j : Fin k, x j * bTilde j tBar) + dualQuadPoly S μ epsMu Y₁ Y₂ tBar -
        (∑ i : I, signReal (ε i) * (TSet i).indicator 1 tBar * y i) - L * δ * Real.sqrt (m : ℝ)) ∧
    SatisfiesBoxJumpMIP N δ xMinus xPlus bTilde deltaMinus deltaPlus

private lemma misdp_grid_slack_eq_trueDualFunc {m k N : ℕ} [NeZero m] {I : Type*} [Fintype I]
    {δ L : ℝ} (hδ : 0 < δ) {x : Fin k → ℝ} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu : ℝ} {ε : I → ℝ}
    {TSet : I → Set (EuclideanSpace ℝ (Fin m))} {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hMIP : SatisfiesBoxJumpMIP N δ xMinus xPlus bTilde deltaMinus deltaPlus)
    (hDisc : ∀ tBar ∈ cubeGridFinset m N δ,
      0 ≤ (∑ j : Fin k, x j * bTilde j tBar) + dualQuadPoly S μ epsMu Y₁ Y₂ tBar -
        (∑ i : I, signReal (ε i) * (TSet i).indicator 1 tBar * y i) - L * δ * Real.sqrt (m : ℝ)) :
    ∀ tBar ∈ cubeGridFinset m N δ,
      0 ≤ trueDualFunc x (fun j ↦ hypercube (xMinus j) (xPlus j)) S μ epsMu ε TSet y Y₁ Y₂ tBar -
        L * δ * Real.sqrt (m : ℝ) := fun tBar htBar ↦ by
  have hsum : ∑ j : Fin k, x j * bTilde j tBar =
      ∑ j : Fin k, x j * (hypercube (xMinus j) (xPlus j)).indicator 1 tBar :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP hδ hMIP j htBar]; rfl
  have hd := hDisc tBar htBar; rwa [hsum, ← trueDualFunc_def] at hd

/-- **Case 2 tractable MISDP safe approximation (general confidence sets, semi-infinite form)**. -/
theorem isCase2SIPFeasible_of_isCase2MISDPFeasible {m k N : ℕ} [NeZero m] {I : Type*} [Fintype I]
    {C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)))}
    {b L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {x : Fin k → ℝ}
    {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ}
    {TSet : I → Set (EuclideanSpace ℝ (Fin m))} {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)}
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hUry : SatisfiesUrysohnApproxOn (scaledUnitCube m ((N : ℝ) * δ)) x
      (fun j ↦ hypercube (xMinus j) (xPlus j)) Xc ε TSet Tc)
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂)
      (scaledUnitCube m ((N : ℝ) * δ)))
    (hGrid : ∀ t ∈ scaledUnitCube m ((N : ℝ) * δ), ∃ tBar ∈ cubeGridFinset m N δ,
      ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      (∀ j : Fin k, t ∈ hypercube (xMinus j) (xPlus j) ↔ tBar ∈ hypercube (xMinus j) (xPlus j)) ∧
      (∀ i : I, t ∈ TSet i ↔ tBar ∈ TSet i))
    (hMISDP : IsCase2MISDPFeasible C N b L δ x S μ epsMu epsSigma ε TSet xMinus xPlus bTilde
      deltaMinus deltaPlus y Y₁ Y₂) :
    IsCase2SIPFeasible C (scaledUnitCube m ((N : ℝ) * δ)) b x Xc S μ epsMu epsSigma ε Tc
      xMinus xPlus y Y₁ Y₂ := by
  obtain ⟨hC, hY₁, hY₂, hy, hobj, hdisc, hMIP⟩ := hMISDP
  refine ⟨hC, hY₁, hY₂, hy, hobj, dualContinuousFunc_nonneg_of_grid (cubeGridFinset m N δ)
    hUry hy hL hlip (fun t ht ↦ ?_) (misdp_grid_slack_eq_trueDualFunc hδ hMIP hdisc)⟩
  obtain ⟨tBar, htBar, hnorm, hX, hTS⟩ := hGrid t ht
  exact ⟨tBar, htBar, cubeGridFinset_subset_scaledUnitCube hδ htBar, hnorm,
    (weightedJumpVal_eq_of_same_indicators y hX hTS).symm.le⟩

/-- **Case 2 end-to-end DRO safe approximation (general confidence sets)**. -/
theorem isCase2Feasible_of_isCase2MISDPFeasible {m k N : ℕ} [NeZero m] {I : Type*} [Fintype I]
    {C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)))}
    {b L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {x : Fin k → ℝ}
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} (hTSet : ∀ i, MeasurableSet (TSet i))
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂)
      (scaledUnitCube m ((N : ℝ) * δ)))
    (hGrid : ∀ t ∈ scaledUnitCube m ((N : ℝ) * δ), ∃ tBar ∈ cubeGridFinset m N δ,
      ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      (∀ j : Fin k, t ∈ hypercube (xMinus j) (xPlus j) ↔ tBar ∈ hypercube (xMinus j) (xPlus j)) ∧
      (∀ i : I, t ∈ TSet i ↔ tBar ∈ TSet i))
    (hMISDP : IsCase2MISDPFeasible C N b L δ x S μ epsMu epsSigma ε TSet xMinus xPlus bTilde
      deltaMinus deltaPlus y Y₁ Y₂) :
    IsCase2Feasible C b
      (momentConfidenceAmbigSet (scaledUnitCube m ((N : ℝ) * δ)) S μ epsMu epsSigma ε TSet)
      x xMinus xPlus := by
  obtain ⟨hC, hY₁, hY₂, hy, hobj, hdisc, hMIP⟩ := hMISDP
  refine ⟨hC, isSimpleDROFeasible_of_isTrueDualFeasible
    (fun j ↦ measurableSet_hypercube (xMinus j) (xPlus j)) hTSet
    ⟨hY₁, hY₂, hy, hobj, trueDualFunc_nonneg_of_grid (cubeGridFinset m N δ) hL hlip (fun t ht ↦ ?_)
      (misdp_grid_slack_eq_trueDualFunc hδ hMIP hdisc)⟩⟩
  obtain ⟨tBar, htBar, hnorm, hX, hTS⟩ := hGrid t ht
  exact ⟨tBar, htBar, cubeGridFinset_subset_scaledUnitCube hδ htBar, hnorm,
    (weightedJumpVal_eq_of_same_indicators y hX hTS).symm.le⟩

/-- **Case 2 tractable MISDP safe approximation without grid-density assumptions** when every
confidence set contains `[0, N * δ]^m`. -/
theorem isCase2SIPFeasible_of_isCase2MISDPFeasible_univ_conf {m k N : ℕ} [NeZero m]
    {I : Type*} [Fintype I]
    {C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)))}
    {b L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {x : Fin k → ℝ}
    {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ}
    {TSet : I → Set (EuclideanSpace ℝ (Fin m))}
    (hTSet_full : ∀ i : I, scaledUnitCube m ((N : ℝ) * δ) ⊆ TSet i)
    {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)} {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hUry : SatisfiesUrysohnApproxOn (scaledUnitCube m ((N : ℝ) * δ)) x
      (fun j ↦ hypercube (xMinus j) (xPlus j)) Xc ε TSet Tc)
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂)
      (scaledUnitCube m ((N : ℝ) * δ)))
    (hMISDP : IsCase2MISDPFeasible C N b L δ x S μ epsMu epsSigma ε TSet xMinus xPlus bTilde
      deltaMinus deltaPlus y Y₁ Y₂) :
    IsCase2SIPFeasible C (scaledUnitCube m ((N : ℝ) * δ)) b x Xc S μ epsMu epsSigma ε Tc
      xMinus xPlus y Y₁ Y₂ := by
  refine isCase2SIPFeasible_of_isCase2MISDPFeasible hδ hL hUry hlip (fun t ht ↦ ?_) hMISDP
  obtain ⟨tBar, htBar, hnorm, hbox⟩ :=
    exists_cubeGrid_same_box_indicator_le hδ hMISDP.2.2.2.2.2.2 (mem_scaledUnitCube_iff.mp ht)
  exact ⟨tBar, htBar, hnorm, hbox, fun i ↦
    ⟨fun _ ↦ hTSet_full i (cubeGridFinset_subset_scaledUnitCube hδ htBar),
      fun _ ↦ hTSet_full i ht⟩⟩

/-- **Case 2 end-to-end DRO safe approximation without grid-density assumptions** when every
confidence set contains `[0, N * δ]^m`. -/
theorem isCase2Feasible_of_isCase2MISDPFeasible_univ_conf {m k N : ℕ} [NeZero m]
    {I : Type*} [Fintype I]
    {C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)))}
    {b L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {x : Fin k → ℝ}
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} (hTSet : ∀ i, MeasurableSet (TSet i))
    (hTSet_full : ∀ i : I, scaledUnitCube m ((N : ℝ) * δ) ⊆ TSet i)
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂)
      (scaledUnitCube m ((N : ℝ) * δ)))
    (hMISDP : IsCase2MISDPFeasible C N b L δ x S μ epsMu epsSigma ε TSet xMinus xPlus bTilde
      deltaMinus deltaPlus y Y₁ Y₂) :
    IsCase2Feasible C b
      (momentConfidenceAmbigSet (scaledUnitCube m ((N : ℝ) * δ)) S μ epsMu epsSigma ε TSet)
      x xMinus xPlus := by
  refine isCase2Feasible_of_isCase2MISDPFeasible hδ hL hTSet hlip (fun t ht ↦ ?_) hMISDP
  obtain ⟨tBar, htBar, hnorm, hbox⟩ :=
    exists_cubeGrid_same_box_indicator_le hδ hMISDP.2.2.2.2.2.2 (mem_scaledUnitCube_iff.mp ht)
  exact ⟨tBar, htBar, hnorm, hbox, fun i ↦
    ⟨fun _ ↦ hTSet_full i (cubeGridFinset_subset_scaledUnitCube hδ htBar),
      fun _ ↦ hTSet_full i ht⟩⟩

/-- Explicit `hausdorffBoxApprox` Urysohn construction for Case 2 when `∀ j, 0 ≤ x j`. -/
theorem satisfiesUrysohnApproxOn_hausdorffBoxApprox {m k N : ℕ} {I : Type*} {δ : ℝ} (hδ : 0 < δ)
    {x : Fin k → ℝ} (hx : ∀ j, 0 ≤ x j) {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    (hle : ∀ j i, (xMinus j).ofLp i ≤ (xPlus j).ofLp i) (ε : I → ℝ)
    {TSet : I → Set (EuclideanSpace ℝ (Fin m))}
    (hTSet_full : ∀ i : I, scaledUnitCube m ((N : ℝ) * δ) ⊆ TSet i) :
    SatisfiesUrysohnApproxOn (scaledUnitCube m ((N : ℝ) * δ)) x
      (fun j ↦ hypercube (xMinus j) (xPlus j))
      (fun j ↦ hausdorffBoxApprox (xMinus j) (xPlus j) (hle j) hδ)
      ε TSet (fun _ ↦ ContinuousMap.const _ 1) := by
  refine ⟨fun j t _ ↦ mul_le_mul_of_nonneg_left
    (indicator_le_hausdorffBoxApprox (xMinus j) (xPlus j) (hle j) hδ t) (hx j), fun i t ht ↦ ?_⟩
  rw [Set.indicator_of_mem (hTSet_full i ht)]; simp

/-- Pointwise equality between `dualContinuousFunc` on `T` and `dualMomentSlack` on the subspace
`T` via `ContinuousMap.restrict`. -/
theorem dualContinuousFunc_eq_dualMomentSlack {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (x : Fin k → ℝ)
    (Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ)
    (Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (t : T) :
    dualContinuousFunc x Xc S μ epsMu ε Tc y Y₁ Y₂ (t : EuclideanSpace ℝ (Fin m)) =
      dualMomentSlack S μ epsMu x (fun j ↦ (Xc j).restrict T) ε (fun i ↦ (Tc i).restrict T)
        y Y₁ Y₂ t := by
  rw [dualContinuousFunc_def, dualQuadPoly_eq_moment_inner, dualMomentSlack_apply_posSecondMoment]
  simp only [ContinuousMap.restrict_apply]; ring

/-- Exact equivalence between `IsContinuousDualFeasible` on `T` and `StrongDuality`'s
`IsDualMomentFeasible` with objective threshold `b ≤ dualMomentObj ε epsSigma S y Y₂`. -/
theorem isContinuousDualFeasible_iff_isDualMomentFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} {b : ℝ} {x : Fin k → ℝ}
    {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ}
    {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)} :
    IsContinuousDualFeasible T b x Xc S μ epsMu epsSigma ε Tc y Y₁ Y₂ ↔
      IsDualMomentFeasible T S μ epsMu x (fun j ↦ (Xc j).restrict T) ε
        (fun i ↦ (Tc i).restrict T) (y, Y₁, Y₂) ∧
      b ≤ dualMomentObj ε epsSigma S y Y₂ := by
  rw [IsContinuousDualFeasible, isDualMomentFeasible_iff, dualMomentObj_def,
    ContinuousMap.le_def]
  refine ⟨fun ⟨hY₁, hY₂, hy, hobj, hslack⟩ ↦ ⟨⟨hY₁, hY₂, hy, fun t ↦ ?_⟩, hobj⟩,
    fun ⟨⟨hY₁, hY₂, hy, hslack⟩, hobj⟩ ↦ ⟨hY₁, hY₂, hy, hobj, fun t ht ↦ ?_⟩⟩
  · rw [ContinuousMap.zero_apply, ← dualContinuousFunc_eq_dualMomentSlack]
    exact hslack t.1 t.2
  · rw [dualContinuousFunc_eq_dualMomentSlack (t := ⟨t, ht⟩)]
    exact hslack ⟨t, ht⟩

/-- Every `IsContinuousDualFeasible` tuple on compact `T` bounds `primalMomentObj` below by `b`
across `primalMomentAmbiguitySet`. -/
theorem IsContinuousDualFeasible.le_primalMomentObj {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] {b : ℝ} {x : Fin k → ℝ}
    {Xc : Fin k → C(EuclideanSpace ℝ (Fin m), ℝ)} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ}
    {Tc : I → C(EuclideanSpace ℝ (Fin m), ℝ)} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hDual : IsContinuousDualFeasible T b x Xc S μ epsMu epsSigma ε Tc y Y₁ Y₂)
    {P : Measure T}
    (hP : P ∈ primalMomentAmbiguitySet T S μ epsMu epsSigma ε (fun i ↦ (Tc i).restrict T)) :
    b ≤ primalMomentObj x (fun j ↦ (Xc j).restrict T) P := by
  obtain ⟨hDM, hobj⟩ := isContinuousDualFeasible_iff_isDualMomentFeasible.mp hDual
  exact hobj.trans (dualMomentObj_le_primalMomentObj (mem_primalMomentAmbiguitySet_iff.mp hP) hDM)

/-- **Case 1 SDP safe approximation on the compact-subspace `trueMomentAmbiguitySet`**. -/
theorem isCase1Feasible_trueMoment_of_isCase1SDPFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {C : Set (Fin k → ℝ)} {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T]
    (T_N : Finset (EuclideanSpace ℝ (Fin m))) {b L δ : ℝ}
    {X : Fin k → Set (EuclideanSpace ℝ (Fin m))} (hX : ∀ j, MeasurableSet (X j))
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} (hTSet : ∀ i, MeasurableSet (TSet i))
    {x : Fin k → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)} (hL : 0 ≤ L)
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂) T)
    (hGrid : ∀ t ∈ T, ∃ tBar ∈ T_N, tBar ∈ T ∧ ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      weightedJumpVal x X ε TSet y tBar ≤ weightedJumpVal x X ε TSet y t)
    (hSDP : IsCase1SDPFeasible C T_N b L δ X S μ epsMu epsSigma ε TSet x y Y₁ Y₂) :
    IsCase1Feasible C b
      (trueMomentAmbiguitySet T S μ epsMu epsSigma ε (fun i ↦ (↑) ⁻¹' TSet i))
      (fun j ↦ (↑) ⁻¹' X j) x := by
  have hpt := trueDualFunc_nonneg_of_grid T_N hL hlip hGrid hSDP.2.2.2.2.2
  have hind : ∀ (A : Set (EuclideanSpace ℝ (Fin m))) (t : T),
      ((↑) ⁻¹' A : Set T).indicator (1 : T → ℝ) t = A.indicator 1 (t : EuclideanSpace ℝ (Fin m)) :=
    fun A t ↦ by by_cases hA : (t : EuclideanSpace ℝ (Fin m)) ∈ A <;> simp [hA]
  refine ⟨hSDP.1, trueSimpleDRO_of_pointwise_dual_ineq
    (fun j ↦ measurable_subtype_coe (hX j)) (fun i ↦ measurable_subtype_coe (hTSet i))
    hSDP.2.1 hSDP.2.2.1 hSDP.2.2.2.1 (by rw [dualMomentObj_def]; exact hSDP.2.2.2.2.1) fun t ↦ ?_⟩
  have ht := hpt t.1 t.2
  rw [trueDualFunc_def, dualQuadPoly_eq_moment_inner] at ht
  rw [simpleFunc_apply]; simp only [hind]; linarith

/-- **Case 2 MISDP safe approximation on the compact-subspace `trueMomentAmbiguitySet`**. -/
theorem isSimpleDROFeasible_trueMoment_of_isCase2MISDPFeasible {m k N : ℕ} [NeZero m]
    {I : Type*} [Fintype I]
    {C : Set ((Fin k → EuclideanSpace ℝ (Fin m)) × (Fin k → EuclideanSpace ℝ (Fin m)))}
    {b L δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {x : Fin k → ℝ}
    {S : Matrix.SymmFrobenius (Fin m)} {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ}
    {ε : I → ℝ} {TSet : I → Set (EuclideanSpace ℝ (Fin m))} (hTSet : ∀ i, MeasurableSet (TSet i))
    {xMinus xPlus : Fin k → EuclideanSpace ℝ (Fin m)}
    {bTilde : Fin k → EuclideanSpace ℝ (Fin m) → ℝ}
    {deltaMinus deltaPlus : Fin k → Fin m → EuclideanSpace ℝ (Fin m) → ℝ} {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hlip : LipschitzOnWith (Real.toNNReal L) (dualQuadPoly S μ epsMu Y₁ Y₂)
      (scaledUnitCube m ((N : ℝ) * δ)))
    (hGrid : ∀ t ∈ scaledUnitCube m ((N : ℝ) * δ), ∃ tBar ∈ cubeGridFinset m N δ,
      ‖t - tBar‖ ≤ δ * Real.sqrt (m : ℝ) ∧
      (∀ j : Fin k, t ∈ hypercube (xMinus j) (xPlus j) ↔ tBar ∈ hypercube (xMinus j) (xPlus j)) ∧
      (∀ i : I, t ∈ TSet i ↔ tBar ∈ TSet i))
    (hMISDP : IsCase2MISDPFeasible C N b L δ x S μ epsMu epsSigma ε TSet xMinus xPlus bTilde
      deltaMinus deltaPlus y Y₁ Y₂) :
    let T := scaledUnitCube m ((N : ℝ) * δ)
    (xMinus, xPlus) ∈ C ∧
      IsSimpleDROFeasible b
        (trueMomentAmbiguitySet T S μ epsMu epsSigma ε (fun i ↦ (↑) ⁻¹' TSet i))
        (fun j ↦ (↑) ⁻¹' hypercube (xMinus j) (xPlus j)) x := by
  intro T
  have _ : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_hypercube _ _)
  obtain ⟨hC, hY₁, hY₂, hy, hobj, hdisc, hMIP⟩ := hMISDP
  refine ⟨hC, (isCase1Feasible_trueMoment_of_isCase1SDPFeasible (C := Set.univ)
    (cubeGridFinset m N δ) (fun j ↦ measurableSet_hypercube (xMinus j) (xPlus j)) hTSet hL hlip
    (fun t ht ↦ ?_) ⟨trivial, hY₁, hY₂, hy, hobj,
      misdp_grid_slack_eq_trueDualFunc hδ hMIP hdisc⟩).2⟩
  obtain ⟨tBar, htBar, hnorm, hX, hTS⟩ := hGrid t ht
  exact ⟨tBar, htBar, cubeGridFinset_subset_scaledUnitCube hδ htBar, hnorm,
    (weightedJumpVal_eq_of_same_indicators y hX hTS).symm.le⟩

end Papers.arxiv_2310_05612

end
