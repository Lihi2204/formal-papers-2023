module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A generalized nonstandard
   finite difference method for a class of autonomous dynamical systems and its applications",
   arXiv:2311.15641 (v1), https://arxiv.org/abs/2311.15641v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15641.Stability
public import Papers.arxiv_2311_15641.Conservation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Beddington–DeAngelis Predator-Prey System: Qualitative Analysis and NSFD Dynamic Consistency

This module formalizes the Beddington–DeAngelis predator-prey dynamical system and its numerical
discretization by generalized nonstandard finite difference (NSFD), nonstandard Euler, and
standard Euler schemes from `arXiv:2311.15641v1` (`Hoang-BookChapter_Finalform.tex`, Subsection 4.2,
Example 4.2) on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

1. **General Beddington–DeAngelis predator-prey system (`predatorPreyVec`)**:
   verification of Condition `(C1)` with `α = max (A - 1) D`, smoothness and explicit Jacobian
   matrix away from `1 + x + y = 0`, complete classification of equilibria, instability of the
   trivial equilibrium `0`, and Condition `(C2)` on `ℝ²` and `ℝ²₊` whenever `A ≠ E`.
2. **Concrete benchmark parameters `A = 6, D = 5, E = 7` (`ppTestVec`, `ppCoexistEq`)**:
   exact equilibrium sets `{0, (6, 7 / 5)}`, exact coexistence Jacobian matrix
   `!![5 / 7, -25 / 7; 1 / 3, -5 / 6]`, exact complex conjugate eigenvalues
   `-5 / 84 ± i √4175 / 84`, local asymptotic stability of `(6, 7 / 5)`, exact NSFD and
   nonstandard Euler thresholds `m_P = m_S = 5` and `φ_P = φ_S = 1 / 5`, unconditional NSFD
   dynamic consistency for `m ≥ 5` (including `m = 51 / 10`), nonstandard Euler dynamic
   consistency with `expDenominator τ` for `τ > 5`, and instability of the standard Euler scheme
   for `Δt > 1 / 5` (in particular `Δt = 1 / 4`).

## Main declarations

* `Papers.arxiv_2311_15641.predatorPreyVec`,
  `Papers.arxiv_2311_15641.predatorPreyVec_satisfiesConditionC1`,
  `Papers.arxiv_2311_15641.predatorPreyVec_satisfiesConditionC2`,
  `Papers.arxiv_2311_15641.predatorPreyVec_satisfiesConditionC2On_nonnegOrthant`.
* `Papers.arxiv_2311_15641.ppTestVec`, `Papers.arxiv_2311_15641.ppCoexistEq`,
  `Papers.arxiv_2311_15641.equilibriumSet_ppTestVec`,
  `Papers.arxiv_2311_15641.equilibriumSetOn_ppTestVec_nonnegOrthant`,
  `Papers.arxiv_2311_15641.jacobianMatrix_ppTestVec_ppCoexistEq`,
  `Papers.arxiv_2311_15641.eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq`,
  `Papers.arxiv_2311_15641.isLocallyAsymptoticallyStable_ppTestVec_ppCoexistEq`,
  `Papers.arxiv_2311_15641.stableEquilibriumSet_ppTestVec`.
* `Papers.arxiv_2311_15641.mP_ppTestVec`, `Papers.arxiv_2311_15641.mS_ppTestVec`,
  `Papers.arxiv_2311_15641.max_mP_mS_ppTestVec`, `Papers.arxiv_2311_15641.phiP_ppTestVec`,
  `Papers.arxiv_2311_15641.phiS_ppTestVec`, `Papers.arxiv_2311_15641.min_phiP_phiS_ppTestVec`.
* `Papers.arxiv_2311_15641.nsfd_ppTestVec_dynamic_consistency`,
  `Papers.arxiv_2311_15641.nsfd_ppTestVec_dynamic_consistency_51_div_10`,
  `Papers.arxiv_2311_15641.nonstandardEuler_ppTestVec_expDenominator_dynamic_consistency`,
  `Papers.arxiv_2311_15641.standardEuler_ppTestVec_unstable_of_gt_one_fifth`,
  `Papers.arxiv_2311_15641.standardEuler_ppTestVec_unstable_quarter`.

## Source correspondence

* `Hoang-BookChapter_Finalform.tex` (`arXiv:2311.15641v1`, Example 4.2, lines 1092–1233):
  - `\label{eq:6}` and Conditions `(C1)`–`(C2)` (lines 1094–1107): `predatorPreyVec`,
    `predatorPreyVec_satisfiesConditionC1`, `predatorPreyVec_satisfiesConditionC2`,
    `predatorPreyVec_satisfiesConditionC2On_nonnegOrthant`.
  - Benchmark parameters `A = 6, D = 5, E = 7`, coexistence equilibrium, Jacobian, and eigenvalues
    (lines 1108–1126): `ppTestVec`, `ppCoexistEq`, `equilibriumSet_ppTestVec`,
    `unique_pos_equilibrium_ppTestVec`, `jacobianMatrix_ppTestVec_ppCoexistEq`,
    `eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq`,
    `isLocallyAsymptoticallyStable_ppTestVec_ppCoexistEq`, `stableEquilibriumSet_ppTestVec`.
  - NSFD threshold `max(m_P, m_S) = 5` and choice `m = 5.1` (lines 1128–1133): `mP_ppTestVec`,
    `mS_ppTestVec`, `max_mP_mS_ppTestVec`, `nsfd_ppTestVec_dynamic_consistency`,
    `nsfd_ppTestVec_dynamic_consistency_51_div_10`.
  - Nonstandard Euler threshold `min(φ_P, φ_S) = 1 / 5` and exponential denominator `τ > 5`
    (lines 1137–1141): `phiP_ppTestVec`, `phiS_ppTestVec`, `min_phiP_phiS_ppTestVec`,
    `nonstandardEuler_ppTestVec_expDenominator_dynamic_consistency`.
  - Standard Euler instability at `Δt = 0.25` (`\label{Figure:3a}`, lines 1134 & 1181):
    `standardEuler_ppTestVec_unstable_of_gt_one_fifth`,
    `standardEuler_ppTestVec_unstable_quarter`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15641

open Filter Matrix Polynomial Set Topology
open scoped ENNReal

/-! ### 1. General Beddington–DeAngelis Predator-Prey System -/

section GeneralPredatorPrey

private lemma fin_two_eq_or_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Beddington–DeAngelis predator-prey vector field
`(x - A x y / (1 + x + y), E x y / (1 + x + y) - D y)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def predatorPreyVec (A D E : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![u 0 - A * u 0 * u 1 / (1 + u 0 + u 1),
      E * u 0 * u 1 / (1 + u 0 + u 1) - D * u 1]

theorem predatorPreyVec_def (A D E : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    predatorPreyVec A D E u =
      WithLp.toLp 2
        ![u 0 - A * u 0 * u 1 / (1 + u 0 + u 1),
          E * u 0 * u 1 / (1 + u 0 + u 1) - D * u 1] := by rfl

@[simp]
theorem predatorPreyVec_apply_zero (A D E : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    predatorPreyVec A D E u 0 = u 0 - A * u 0 * u 1 / (1 + u 0 + u 1) := by rfl

@[simp]
theorem predatorPreyVec_apply_one (A D E : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    predatorPreyVec A D E u 1 = E * u 0 * u 1 / (1 + u 0 + u 1) - D * u 1 := by rfl

@[simp]
theorem predatorPreyVec_zero (A D E : ℝ) : predatorPreyVec A D E 0 = 0 := by
  ext i
  rcases fin_two_eq_or_eq i with rfl | rfl <;> simp

/-- For `A > 0` and `E > 0`, `predatorPreyVec A D E` satisfies Condition `(C1)` with parameter
`max (A - 1) D`. -/
theorem predatorPreyVec_satisfiesConditionC1 {A D E : ℝ} (hA : 0 < A) (hE : 0 < E) :
    SatisfiesConditionC1 (predatorPreyVec A D E) (max (A - 1) D) := by
  rw [satisfiesConditionC1_iff]
  intro u hu i
  have hu0 : 0 ≤ u 0 := ODE.mem_nonnegOrthant_iff.mp hu 0
  have hu1 : 0 ≤ u 1 := ODE.mem_nonnegOrthant_iff.mp hu 1
  have hden : 0 < 1 + u 0 + u 1 := by linarith
  rcases fin_two_eq_or_eq i with rfl | rfl
  · rw [predatorPreyVec_apply_zero]
    have hA_le : A ≤ 1 + max (A - 1) D := by linarith [le_max_left (A - 1) D]
    have hquot : A * u 1 / (1 + u 0 + u 1) ≤ 1 + max (A - 1) D := by
      rw [div_le_iff₀ hden]
      have h1 : A * u 1 ≤ A * (1 + u 0 + u 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hA.le
      have h2 : A * (1 + u 0 + u 1) ≤ (1 + max (A - 1) D) * (1 + u 0 + u 1) :=
        mul_le_mul_of_nonneg_right hA_le hden.le
      exact h1.trans h2
    have hrew : u 0 - A * u 0 * u 1 / (1 + u 0 + u 1) + max (A - 1) D * u 0 =
        u 0 * (1 + max (A - 1) D - A * u 1 / (1 + u 0 + u 1)) := by
      field_simp [hden.ne']; ring
    rw [hrew]
    exact mul_nonneg hu0 (sub_nonneg.mpr hquot)
  · rw [predatorPreyVec_apply_one]
    have hterm1 : 0 ≤ E * u 0 * u 1 / (1 + u 0 + u 1) :=
      div_nonneg (mul_nonneg (mul_nonneg hE.le hu0) hu1) hden.le
    have hterm2 : 0 ≤ (max (A - 1) D - D) * u 1 :=
      mul_nonneg (sub_nonneg.mpr (le_max_right (A - 1) D)) hu1
    linarith

/-- Existential Condition `(C1)` for `predatorPreyVec A D E` when `A > 0` and `E > 0`. -/
theorem predatorPreyVec_hasConditionC1 {A D E : ℝ} (hA : 0 < A) (hE : 0 < E) :
    HasConditionC1 (predatorPreyVec A D E) :=
  hasConditionC1_iff.mpr ⟨max (A - 1) D, predatorPreyVec_satisfiesConditionC1 hA hE⟩

/-- When `D > 0`, the positivity threshold `mP (max (A - 1) D)` simplifies to `max (A - 1) D`. -/
theorem predatorPreyVec_mP_eq (A : ℝ) {D : ℝ} (hD : 0 < D) :
    mP (max (A - 1) D) = max (A - 1) D := by
  rw [mP_apply, max_eq_left (hD.le.trans (le_max_right (A - 1) D))]

/-- When `D > 0`, `phiP (max (A - 1) D) = ENNReal.ofReal (max (A - 1) D)⁻¹`. -/
theorem predatorPreyVec_phiP_eq (A : ℝ) {D : ℝ} (hD : 0 < D) :
    phiP (max (A - 1) D) = ENNReal.ofReal (max (A - 1) D)⁻¹ := by
  have hpos : 0 < max (A - 1) D := hD.trans_le (le_max_right (A - 1) D)
  rw [phiP_def]
  split_ifs with h
  · linarith
  · rfl

/-- Every equilibrium `u` of `predatorPreyVec A D E` (`D > 0`) satisfies `1 + u 0 + u 1 ≠ 0`. -/
theorem denom_ne_zero_of_mem_equilibriumSet_predatorPreyVec {A D E : ℝ} (hD : 0 < D)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ equilibriumSet (predatorPreyVec A D E)) :
    1 + u 0 + u 1 ≠ 0 := by
  intro hden
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (mem_equilibriumSet_iff.mp hu)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (mem_equilibriumSet_iff.mp hu)
  simp only [predatorPreyVec_apply_zero, predatorPreyVec_apply_one, PiLp.zero_apply, hden,
    div_zero, sub_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0 h1
  have hu1 : u 1 = 0 := h1.resolve_left hD.ne'
  linarith

private lemma contDiffAt_euclidean_finTwo {φ₀ φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} {k : WithTop ℕ∞}
    (h₀ : ContDiffAt ℝ k φ₀ u) (h₁ : ContDiffAt ℝ k φ₁ u) :
    ContDiffAt ℝ k (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![φ₀ v, φ₁ v] : EuclideanSpace ℝ (Fin 2))) u := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hpi : ContDiffAt ℝ k (fun v : EuclideanSpace ℝ (Fin 2) ↦ ![φ₀ v, φ₁ v]) u := by
    rw [contDiffAt_pi]
    intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff.contDiffAt.comp u hpi

private lemma hasFDerivAt_euclidean_finTwo {φ₀ φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (h₀ : HasFDerivAt φ₀ L₀ u) (h₁ : HasFDerivAt φ₁ L₁ u)
    {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₀ : ∀ v, L₀ v = M 0 0 * v 0 + M 0 1 * v 1)
    (hM₁ : ∀ v, L₁ v = M 1 0 * v 0 + M 1 1 * v 1) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![φ₀ v, φ₁ v] : EuclideanSpace ℝ (Fin 2)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M) u := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let Lpi : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L₀ else L₁
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ ![φ₀ v, φ₁ v]) Lpi u := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [Lpi] using h₀
    · simpa [Lpi] using h₁
  have hclm : (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp Lpi =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    ext i; fin_cases i
    · simp [e, Lpi, hM₀ v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [e, Lpi, hM₁ v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hclm]
  exact (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp u hpi

/-- Away from `1 + u 0 + u 1 = 0`, `predatorPreyVec A D E` is smooth (`C^k` for any `k`). -/
theorem contDiffAt_predatorPreyVec {A D E : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hden : 1 + u 0 + u 1 ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (predatorPreyVec A D E) u := by
  have hp0 : ContDiffAt ℝ k (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) u :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ k (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) u :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt
  have hs : ContDiffAt ℝ k (fun v : EuclideanSpace ℝ (Fin 2) ↦ 1 + v 0 + v 1) u :=
    (contDiffAt_const.add hp0).add hp1
  exact contDiffAt_euclidean_finTwo
    (hp0.sub (((contDiffAt_const.mul hp0).mul hp1).div hs hden))
    ((((contDiffAt_const.mul hp0).mul hp1).div hs hden).sub (contDiffAt_const.mul hp1))

/-- Every equilibrium of `predatorPreyVec A D E` (`D > 0`) is a smooth point of the vector
field. -/
theorem contDiffAt_predatorPreyVec_of_mem_equilibriumSet {A D E : ℝ} (hD : 0 < D)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ equilibriumSet (predatorPreyVec A D E))
    {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (predatorPreyVec A D E) u :=
  contDiffAt_predatorPreyVec (denom_ne_zero_of_mem_equilibriumSet_predatorPreyVec hD hu)

/-- Explicit Fréchet derivative of `predatorPreyVec A D E` at any `u` with `1 + u 0 + u 1 ≠ 0`. -/
theorem hasFDerivAt_predatorPreyVec {A D E : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hden : 1 + u 0 + u 1 ≠ 0) :
    HasFDerivAt (predatorPreyVec A D E)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        !![1 - A * u 1 * (1 + u 1) / (1 + u 0 + u 1) ^ 2,
           -A * u 0 * (1 + u 0) / (1 + u 0 + u 1) ^ 2;
           E * u 1 * (1 + u 1) / (1 + u 0 + u 1) ^ 2,
           E * u 0 * (1 + u 0) / (1 + u 0 + u 1) ^ 2 - D]) u := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) p0 u := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) p1 u := p1.hasFDerivAt
  have hprod : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * v 1)
      (u 0 • p1 + u 1 • p0) u := hp0.mul hp1
  have hsum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ 1 + v 0 + v 1) (p0 + p1) u := by
    have hraw := ((hasFDerivAt_const (1 : ℝ) u).fun_add hp0).fun_add hp1
    rwa [zero_add] at hraw
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hden).comp u hsum
  have hquot : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * v 1 / (1 + v 0 + v 1)) _ u :=
    (hprod.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ (div_eq_mul_inv _ _).symm)
  have h0 : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 - A * v 0 * v 1 / (1 + v 0 + v 1)) _ u :=
    (hp0.fun_sub (hquot.const_mul A)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by ring)
  have h1 : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ E * v 0 * v 1 / (1 + v 0 + v 1) - D * v 1) _ u :=
    ((hquot.const_mul E).fun_sub (hp1.const_mul D)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by ring)
  refine hasFDerivAt_euclidean_finTwo h0 h1 (fun v ↦ ?_) (fun v ↦ ?_)
  · simp [p0, p1]; field_simp [hden]; ring
  · simp [p0, p1]; field_simp [hden]; ring

/-- Jacobian matrix of `predatorPreyVec A D E` at `0` equals `!![1, 0; 0, -D]`. -/
theorem jacobianMatrix_predatorPreyVec_zero (A D E : ℝ) :
    jacobianMatrix (predatorPreyVec A D E) 0 = !![1, 0; 0, -D] := by
  have hden : 1 + (0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
    simp
  rw [jacobianMatrix_of_hasFDerivAt (hasFDerivAt_predatorPreyVec hden)]
  ext i j
  rcases fin_two_eq_or_eq i with rfl | rfl <;> rcases fin_two_eq_or_eq j with rfl | rfl <;> simp

private lemma hasFDerivAt_predatorPreyVec_zero (A D E : ℝ) :
    HasFDerivAt (predatorPreyVec A D E) (Matrix.toEuclideanCLM (𝕜 := ℝ) !![1, 0; 0, -D]) 0 := by
  have hden : 1 + (0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
    simp
  rw [← jacobianMatrix_predatorPreyVec_zero A D E, toEuclideanCLM_jacobianMatrix]
  exact ((contDiffAt_predatorPreyVec (A := A) (D := D) (E := E) (k := 1) hden).differentiableAt
    one_ne_zero).hasFDerivAt

private lemma mem_eigenvalueSet_diag_one_iff (b : ℝ) (z : ℂ) :
    z ∈ eigenvalueSet !![(1 : ℝ), 0; 0, b] ↔ z = 1 ∨ z = (b : ℂ) := by
  rw [mem_eigenvalueSet_iff, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of,
    Matrix.det_fin_two_of]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_one, mul_zero, sub_zero]
  have hfac : z ^ 2 - (1 + (b : ℂ)) * z + 1 * (b : ℂ) = (z - 1) * (z - (b : ℂ)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The trivial equilibrium `0` of `predatorPreyVec A D E` is always unstable. -/
theorem not_isLyapunovStable_predatorPreyVec_zero (A D E : ℝ) :
    ¬ ODE.IsLyapunovStable (predatorPreyVec A D E) 0 := by
  have hden : 1 + (0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 := by
    simp
  have h1 : (1 : ℂ) ∈ eigenvalueSet !![1, 0; 0, -D] :=
    (mem_eigenvalueSet_diag_one_iff (-D) 1).mpr (Or.inl rfl)
  exact continuousIndirectLyapunov_unstable (predatorPreyVec_zero A D E)
    (contDiffAt_predatorPreyVec hden) (hasFDerivAt_predatorPreyVec_zero A D E)
    ⟨1, h1, by norm_num⟩

private lemma eq_coexist_of_mem_equilibriumSet {A D E : ℝ} (hD : 0 < D)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ equilibriumSet (predatorPreyVec A D E))
    (hu1 : u 1 ≠ 0) :
    (A * (E - D) - E) * u 1 = E ∧ E * u 0 = A * D * u 1 := by
  have hden := denom_ne_zero_of_mem_equilibriumSet_predatorPreyVec hD hu
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (mem_equilibriumSet_iff.mp hu)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (mem_equilibriumSet_iff.mp hu)
  simp only [predatorPreyVec_apply_zero, predatorPreyVec_apply_one, PiLp.zero_apply] at h0 h1
  have hu0 : u 0 ≠ 0 := by
    intro hz0
    rw [hz0, mul_zero, zero_mul, zero_div, zero_sub, neg_eq_zero, mul_eq_zero] at h1
    exact hu1 (h1.resolve_left hD.ne')
  have hs_eq_Ay : 1 + u 0 + u 1 = A * u 1 := by
    have hmul : u 0 * (1 + u 0 + u 1 - A * u 1) = 0 := by
      have h := congrArg (fun x ↦ x * (1 + u 0 + u 1)) h0
      simp only [sub_mul, zero_mul, div_mul_cancel₀ _ hden] at h
      linear_combination h
    linarith [(mul_eq_zero.mp hmul).resolve_left hu0]
  have hEx : E * u 0 = D * (1 + u 0 + u 1) := by
    have hmul : u 1 * (E * u 0 - D * (1 + u 0 + u 1)) = 0 := by
      have h := congrArg (fun x ↦ x * (1 + u 0 + u 1)) h1
      simp only [sub_mul, zero_mul, div_mul_cancel₀ _ hden] at h
      linear_combination h
    linarith [(mul_eq_zero.mp hmul).resolve_left hu1]
  have hEx' : E * u 0 = A * D * u 1 := by rw [hEx, hs_eq_Ay]; ring
  refine ⟨?_, hEx'⟩
  have hE_Ay : E * (1 + u 0 + u 1) = E * (A * u 1) := congrArg (E * ·) hs_eq_Ay
  linear_combination -hE_Ay + hEx'

/-- When `A * (E - D) - E = 0` (`D, E > 0`), `0` is the unique equilibrium of
`predatorPreyVec A D E`. -/
theorem equilibriumSet_predatorPreyVec_eq_singleton_of_eq {A D E : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hΔ : A * (E - D) - E = 0) :
    equilibriumSet (predatorPreyVec A D E) = {0} := by
  ext u
  rw [mem_equilibriumSet_iff, mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ by rw [h, predatorPreyVec_zero]⟩
  by_cases hu1 : u 1 = 0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu
    simp only [predatorPreyVec_apply_zero, PiLp.zero_apply, hu1, mul_zero, zero_div,
      sub_zero] at h0
    ext i
    rcases fin_two_eq_or_eq i with rfl | rfl <;> simp [h0, hu1]
  · obtain ⟨hlin, _⟩ := eq_coexist_of_mem_equilibriumSet hD (mem_equilibriumSet_iff.mpr hu) hu1
    rw [hΔ, zero_mul] at hlin
    exact False.elim (hE.ne' hlin.symm)

/-- When `A * (E - D) - E ≠ 0` (`A, D, E > 0`), `predatorPreyVec A D E` has exact equilibrium set
`{0, (A D / (A (E - D) - E), E / (A (E - D) - E))}`. -/
theorem equilibriumSet_predatorPreyVec_eq_pair_of_ne {A D E : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hΔ : A * (E - D) - E ≠ 0) :
    equilibriumSet (predatorPreyVec A D E) =
      {0, WithLp.toLp 2 ![A * D / (A * (E - D) - E), E / (A * (E - D) - E)]} := by
  set Δ : ℝ := A * (E - D) - E with hΔ_def
  set ustar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![A * D / Δ, E / Δ]
  have hustar0 : ustar 0 = A * D / Δ := rfl
  have hustar1 : ustar 1 = E / Δ := rfl
  have hnum : Δ + A * D + E = A * E := by rw [hΔ_def]; ring
  have hs : 1 + ustar 0 + ustar 1 = A * E / Δ := by
    rw [hustar0, hustar1]
    apply mul_right_cancel₀ hΔ
    field_simp [hΔ]
    linear_combination hnum
  ext u
  rw [mem_equilibriumSet_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · by_cases hu1 : u 1 = 0
    · left
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu
      simp only [predatorPreyVec_apply_zero, PiLp.zero_apply, hu1, mul_zero, zero_div,
        sub_zero] at h0
      ext i
      rcases fin_two_eq_or_eq i with rfl | rfl <;> simp [h0, hu1]
    · right
      obtain ⟨hlin, hEx⟩ :=
        eq_coexist_of_mem_equilibriumSet hD (mem_equilibriumSet_iff.mpr hu) hu1
      have hy : u 1 = E / Δ := (eq_div_iff hΔ).mpr (by linear_combination hlin)
      have hx : u 0 = A * D / Δ := by
        apply mul_left_cancel₀ hE.ne'
        rw [hEx, hy]
        field_simp [hΔ]
      ext i
      rcases fin_two_eq_or_eq i with rfl | rfl <;> simp [hustar0, hustar1, hx, hy]
  · rintro (rfl | rfl)
    · exact predatorPreyVec_zero A D E
    · have hAE : A * E ≠ 0 := mul_ne_zero hA.ne' hE.ne'
      ext i
      rcases fin_two_eq_or_eq i with rfl | rfl
      · rw [predatorPreyVec_apply_zero, PiLp.zero_apply, hs, hustar0, hustar1]
        field_simp [hΔ, hAE]; ring
      · rw [predatorPreyVec_apply_one, PiLp.zero_apply, hs, hustar0, hustar1]
        field_simp [hΔ, hAE]; ring

/-- Explicit Jacobian matrix of `predatorPreyVec A D E` at the coexistence equilibrium
`(A D / (A (E - D) - E), E / (A (E - D) - E))` when `A, D, E > 0` and `A (E - D) - E ≠ 0`. -/
theorem jacobianMatrix_predatorPreyVec_coexist {A D E : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hΔ : A * (E - D) - E ≠ 0) :
    jacobianMatrix (predatorPreyVec A D E)
        (WithLp.toLp 2 ![A * D / (A * (E - D) - E), E / (A * (E - D) - E)]) =
      !![D / E, -(A - 1) * D / E; (E - D) / A, -D / A] := by
  set Δ : ℝ := A * (E - D) - E with hΔ_def
  set ustar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![A * D / Δ, E / Δ]
  have hustar0 : ustar 0 = A * D / Δ := rfl
  have hustar1 : ustar 1 = E / Δ := rfl
  have hu_mem : ustar ∈ equilibriumSet (predatorPreyVec A D E) := by
    rw [equilibriumSet_predatorPreyVec_eq_pair_of_ne hA hD hE hΔ]
    exact mem_insert_of_mem 0 (mem_singleton ustar)
  have hden := denom_ne_zero_of_mem_equilibriumSet_predatorPreyVec hD hu_mem
  rw [jacobianMatrix_of_hasFDerivAt (hasFDerivAt_predatorPreyVec hden)]
  have hnum : Δ + A * D + E = A * E := by rw [hΔ_def]; ring
  have hs : 1 + ustar 0 + ustar 1 = A * E / Δ := by
    rw [hustar0, hustar1]
    apply mul_right_cancel₀ hΔ
    field_simp [hΔ]; linear_combination hnum
  have h1y : 1 + E / Δ = A * (E - D) / Δ := by
    apply mul_right_cancel₀ hΔ
    field_simp [hΔ]; linear_combination hΔ_def
  have h1x : 1 + A * D / Δ = E * (A - 1) / Δ := by
    apply mul_right_cancel₀ hΔ
    field_simp [hΔ]; linear_combination hΔ_def
  rw [hs, hustar0, hustar1, h1y, h1x]
  have hA0 : A ≠ 0 := hA.ne'
  have hE0 : E ≠ 0 := hE.ne'
  ext i j
  rcases fin_two_eq_or_eq i with rfl | rfl <;> rcases fin_two_eq_or_eq j with rfl | rfl
  · simp only [of_apply, cons_val_zero]
    field_simp [hΔ, hA0, hE0]; ring
  · simp only [of_apply, cons_val_zero, cons_val_one]
    field_simp [hΔ, hA0, hE0]
  · simp only [of_apply, cons_val_zero, cons_val_one]
    field_simp [hΔ, hA0, hE0]
  · simp only [of_apply, cons_val_one, cons_val_zero]
    field_simp [hΔ, hA0, hE0]; ring

private lemma isSpectrallyHyperbolic_fin_two_of_trace_ne_zero_of_det_ne_zero
    {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace ≠ 0) (hdet : M.det ≠ 0) :
    M.IsSpectrallyHyperbolic := by
  rw [Matrix.isSpectrallyHyperbolic_iff]
  intro z hz hre0
  rw [Matrix.charpoly_fin_two] at hz
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
  have hz_eq : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre0]
  rw [hz_eq, mul_pow, Complex.I_sq] at hz
  have him : M.trace = 0 ∨ z.im = 0 := by simpa [sq] using congrArg Complex.im hz
  have him0 : z.im = 0 := him.resolve_left htr
  have hre : M.det = 0 := by simpa [sq, him0] using congrArg Complex.re hz
  exact hdet hre

private lemma isHyperbolicEquilibrium_predatorPreyVec_zero {A D E : ℝ} (hD : 0 < D) :
    ODE.IsHyperbolicEquilibrium (predatorPreyVec A D E) 0 := by
  rw [ODE.isHyperbolicEquilibrium_iff]
  refine ⟨predatorPreyVec_zero A D E, Matrix.toEuclideanCLM (𝕜 := ℝ) !![1, 0; 0, -D],
    hasFDerivAt_predatorPreyVec_zero A D E, ?_⟩
  rw [Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff, Matrix.isSpectrallyHyperbolic_iff]
  intro z hz
  rcases (mem_eigenvalueSet_diag_one_iff (-D) z).mp (mem_eigenvalueSet_iff.mpr hz) with rfl | rfl
  · norm_num
  · simp [hD.ne']

/-- **Condition `(C2)` for the Beddington–DeAngelis predator-prey system**: for `A, D, E > 0`
with `A ≠ E`, `predatorPreyVec A D E` has finitely many equilibria and every equilibrium is
hyperbolic. -/
theorem predatorPreyVec_satisfiesConditionC2 {A D E : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hAE : A ≠ E) :
    SatisfiesConditionC2 (predatorPreyVec A D E) := by
  rw [satisfiesConditionC2_iff]
  by_cases hΔ : A * (E - D) - E = 0
  · rw [equilibriumSet_predatorPreyVec_eq_singleton_of_eq hD hE hΔ]
    refine ⟨finite_singleton 0, fun u hu ↦ ?_⟩
    rw [mem_singleton_iff.mp hu]
    exact isHyperbolicEquilibrium_predatorPreyVec_zero hD
  · rw [equilibriumSet_predatorPreyVec_eq_pair_of_ne hA hD hE hΔ]
    set ustar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![A * D / (A * (E - D) - E), E / (A * (E - D) - E)]
    refine ⟨(finite_singleton ustar).insert 0, fun u hu ↦ ?_⟩
    rcases mem_insert_iff.mp hu with rfl | hu'
    · exact isHyperbolicEquilibrium_predatorPreyVec_zero hD
    · rw [mem_singleton_iff.mp hu']
      have hu_mem : ustar ∈ equilibriumSet (predatorPreyVec A D E) := by
        rw [equilibriumSet_predatorPreyVec_eq_pair_of_ne hA hD hE hΔ]
        exact mem_insert_of_mem 0 (mem_singleton ustar)
      have hden := denom_ne_zero_of_mem_equilibriumSet_predatorPreyVec hD hu_mem
      set J : Matrix (Fin 2) (Fin 2) ℝ := !![D / E, -(A - 1) * D / E; (E - D) / A, -D / A]
      have hJ_eq : jacobianMatrix (predatorPreyVec A D E) ustar = J :=
        jacobianMatrix_predatorPreyVec_coexist hA hD hE hΔ
      have hf' :
          HasFDerivAt (predatorPreyVec A D E) (Matrix.toEuclideanCLM (𝕜 := ℝ) J) ustar := by
        rw [← hJ_eq, toEuclideanCLM_jacobianMatrix]
        exact ((contDiffAt_predatorPreyVec (k := 1) hden).differentiableAt
          one_ne_zero).hasFDerivAt
      have htr : J.trace ≠ 0 := by
        rw [Matrix.trace_fin_two_of]
        have hrew : D / E + -D / A = D * (A - E) / (A * E) := by
          field_simp [hA.ne', hE.ne']; ring
        rw [hrew]
        exact div_ne_zero (mul_ne_zero hD.ne' (sub_ne_zero.mpr hAE)) (mul_ne_zero hA.ne' hE.ne')
      have hdet : J.det ≠ 0 := by
        rw [Matrix.det_fin_two_of]
        have hrew : D / E * (-D / A) - -(A - 1) * D / E * ((E - D) / A) =
            D * (A * (E - D) - E) / (A * E) := by
          field_simp [hA.ne', hE.ne']; ring
        rw [hrew]
        exact div_ne_zero (mul_ne_zero hD.ne' hΔ) (mul_ne_zero hA.ne' hE.ne')
      rw [ODE.isHyperbolicEquilibrium_iff]
      exact ⟨mem_equilibriumSet_iff.mp hu_mem, Matrix.toEuclideanCLM (𝕜 := ℝ) J, hf',
        (Matrix.isSpectrallyHyperbolic_toEuclideanCLM_iff J).mpr
          (isSpectrallyHyperbolic_fin_two_of_trace_ne_zero_of_det_ne_zero htr hdet)⟩

/-- Condition `(C2)` restricted to the nonnegative orthant `ℝ²₊` for `predatorPreyVec A D E`
when `A, D, E > 0` and `A ≠ E`. -/
theorem predatorPreyVec_satisfiesConditionC2On_nonnegOrthant {A D E : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hE : 0 < E) (hAE : A ≠ E) :
    SatisfiesConditionC2On (predatorPreyVec A D E) (ODE.nonnegOrthant (Fin 2)) := by
  obtain ⟨hfin, hhyp⟩ :=
    satisfiesConditionC2_iff.mp (predatorPreyVec_satisfiesConditionC2 hA hD hE hAE)
  rw [satisfiesConditionC2On_iff]
  exact ⟨hfin.subset fun u hu ↦ mem_equilibriumSet_iff.mpr (mem_equilibriumSetOn_iff.mp hu).2,
    fun u hu ↦ hhyp u (mem_equilibriumSet_iff.mpr (mem_equilibriumSetOn_iff.mp hu).2)⟩

end GeneralPredatorPrey

/-! ### 2. Concrete Benchmark System `A = 6, D = 5, E = 7` and NSFD / Euler Analysis -/

section ConcreteBenchmark

/-- Benchmark predator-prey vector field `predatorPreyVec 6 5 7`. -/
noncomputable def ppTestVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  predatorPreyVec 6 5 7

theorem ppTestVec_def : ppTestVec = predatorPreyVec 6 5 7 := by rfl

@[simp]
theorem ppTestVec_apply (u : EuclideanSpace ℝ (Fin 2)) :
    ppTestVec u = predatorPreyVec 6 5 7 u := by rfl

/-- Unique positive coexistence equilibrium `(6, 7 / 5)` of `ppTestVec`. -/
noncomputable def ppCoexistEq : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![6, 7 / 5]

theorem ppCoexistEq_def : ppCoexistEq = WithLp.toLp 2 ![6, 7 / 5] := by rfl

@[simp]
theorem ppCoexistEq_apply_zero : ppCoexistEq 0 = 6 := by rfl

@[simp]
theorem ppCoexistEq_apply_one : ppCoexistEq 1 = 7 / 5 := by rfl

/-- `ppCoexistEq` lies in the nonnegative orthant `ℝ²₊`. -/
theorem ppCoexistEq_mem_nonnegOrthant : ppCoexistEq ∈ ODE.nonnegOrthant (Fin 2) := by
  rw [ODE.mem_nonnegOrthant_iff]
  intro i
  rcases fin_two_eq_or_eq i with rfl | rfl <;> norm_num

/-- Exact equilibrium set `equilibriumSet ppTestVec = {0, ppCoexistEq}` on `ℝ²`. -/
theorem equilibriumSet_ppTestVec : equilibriumSet ppTestVec = {0, ppCoexistEq} := by
  rw [ppTestVec_def, equilibriumSet_predatorPreyVec_eq_pair_of_ne (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  congr 2
  ext i
  rcases fin_two_eq_or_eq i with rfl | rfl <;> norm_num

/-- Exact nonnegative-orthant equilibrium set
`equilibriumSetOn ppTestVec (ODE.nonnegOrthant (Fin 2)) = {0, ppCoexistEq}`. -/
theorem equilibriumSetOn_ppTestVec_nonnegOrthant :
    equilibriumSetOn ppTestVec (ODE.nonnegOrthant (Fin 2)) = {0, ppCoexistEq} := by
  ext u
  rw [mem_equilibriumSetOn_iff, ← mem_equilibriumSet_iff, equilibriumSet_ppTestVec,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h ↦ h.2, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨ODE.zero_mem_nonnegOrthant (Fin 2), Or.inl rfl⟩
  · exact ⟨ppCoexistEq_mem_nonnegOrthant, Or.inr rfl⟩

/-- `ppCoexistEq = (6, 7 / 5)` is the unique strictly positive equilibrium of `ppTestVec`. -/
theorem unique_pos_equilibrium_ppTestVec :
    {u ∈ equilibriumSet ppTestVec | 0 < u 0 ∧ 0 < u 1} = {ppCoexistEq} := by
  ext u
  simp only [mem_ofPred_eq, equilibriumSet_ppTestVec, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl, hpos⟩
    · simp at hpos
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, by norm_num, by norm_num⟩

/-- Exact Jacobian matrix of `ppTestVec` at `ppCoexistEq`: `!![5 / 7, -25 / 7; 1 / 3, -5 / 6]`. -/
theorem jacobianMatrix_ppTestVec_ppCoexistEq :
    jacobianMatrix ppTestVec ppCoexistEq = !![5 / 7, -25 / 7; 1 / 3, -5 / 6] := by
  have heq : ppCoexistEq =
      WithLp.toLp 2 ![(6 : ℝ) * 5 / (6 * (7 - 5) - 7), 7 / (6 * (7 - 5) - 7)] := by
    ext i
    rcases fin_two_eq_or_eq i with rfl | rfl <;> norm_num
  rw [ppTestVec_def, heq, jacobianMatrix_predatorPreyVec_coexist (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  ext i j
  rcases fin_two_eq_or_eq i with rfl | rfl <;>
    rcases fin_two_eq_or_eq j with rfl | rfl <;> norm_num

/-- Exact complex conjugate eigenvalue set `-5 / 84 ± i √4175 / 84` of
`jacobianMatrix ppTestVec ppCoexistEq`. -/
theorem eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq :
    eigenvalueSet (jacobianMatrix ppTestVec ppCoexistEq) =
      {(-5 / 84 : ℂ) + Complex.I * (Real.sqrt 4175 / 84),
       (-5 / 84 : ℂ) - Complex.I * (Real.sqrt 4175 / 84)} := by
  rw [jacobianMatrix_ppTestVec_ppCoexistEq]
  ext z
  rw [mem_eigenvalueSet_iff, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of,
    Matrix.det_fin_two_of, mem_insert_iff, mem_singleton_iff]
  have htr : ((5 : ℝ) / 7 + -5 / 6 : ℝ) = -5 / 42 := by norm_num
  have hdet : ((5 : ℝ) / 7 * (-5 / 6) - -25 / 7 * (1 / 3) : ℝ) = 25 / 42 := by norm_num
  rw [htr, hdet]
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
  have hs : (Real.sqrt 4175 : ℂ) ^ 2 = 4175 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 4175 by norm_num)
  have hIs : (Complex.I * ((Real.sqrt 4175 : ℂ) / 84)) ^ 2 = -4175 / 7056 := by
    rw [mul_pow, Complex.I_sq, div_pow, hs]; norm_num
  have hfac : z ^ 2 - ((-5 / 42 : ℝ) : ℂ) * z + ((25 / 42 : ℝ) : ℂ) =
      (z - ((-5 / 84 : ℂ) + Complex.I * (Real.sqrt 4175 / 84))) *
        (z - ((-5 / 84 : ℂ) - Complex.I * (Real.sqrt 4175 / 84))) := by
    push_cast
    linear_combination hIs
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma re_and_norm_sq_of_mem_eigenvalueSet_ppCoexistEq {z : ℂ}
    (hz : z ∈ eigenvalueSet (jacobianMatrix ppTestVec ppCoexistEq)) :
    z.re = -5 / 84 ∧ ‖z‖ ^ 2 = 25 / 42 ∧ -‖z‖ ^ 2 / (2 * z.re) = 5 := by
  rw [eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq, mem_insert_iff, mem_singleton_iff] at hz
  have hsq : Real.sqrt 4175 ^ 2 = 4175 := Real.sq_sqrt (by norm_num)
  rcases hz with rfl | rfl
  · have hre : ((-5 / 84 : ℂ) + Complex.I * (Real.sqrt 4175 / 84)).re = -5 / 84 := by simp
    have him : ((-5 / 84 : ℂ) + Complex.I * (Real.sqrt 4175 / 84)).im =
        Real.sqrt 4175 / 84 := by simp
    have hnsq : ‖(-5 / 84 : ℂ) + Complex.I * (Real.sqrt 4175 / 84)‖ ^ 2 = 25 / 42 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      linear_combination (1 / 7056 : ℝ) * hsq
    exact ⟨hre, hnsq, by rw [hre, hnsq]; norm_num⟩
  · have hre : ((-5 / 84 : ℂ) - Complex.I * (Real.sqrt 4175 / 84)).re = -5 / 84 := by simp
    have him : ((-5 / 84 : ℂ) - Complex.I * (Real.sqrt 4175 / 84)).im =
        -(Real.sqrt 4175 / 84) := by simp
    have hnsq : ‖(-5 / 84 : ℂ) - Complex.I * (Real.sqrt 4175 / 84)‖ ^ 2 = 25 / 42 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      linear_combination (1 / 7056 : ℝ) * hsq
    exact ⟨hre, hnsq, by rw [hre, hnsq]; norm_num⟩

/-- `ppCoexistEq = (6, 7 / 5)` is locally asymptotically stable for `ppTestVec`. -/
theorem isLocallyAsymptoticallyStable_ppTestVec_ppCoexistEq :
    ODE.IsLocallyAsymptoticallyStable ppTestVec ppCoexistEq := by
  have hu_mem : ppCoexistEq ∈ equilibriumSet ppTestVec := by
    rw [equilibriumSet_ppTestVec]; exact mem_insert_of_mem 0 (mem_singleton ppCoexistEq)
  have hf_c1 : ContDiffAt ℝ 1 ppTestVec ppCoexistEq := by
    rw [ppTestVec_def]
    exact contDiffAt_predatorPreyVec_of_mem_equilibriumSet (by norm_num) hu_mem
  have hf' : HasFDerivAt ppTestVec
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix ppTestVec ppCoexistEq)) ppCoexistEq := by
    rw [toEuclideanCLM_jacobianMatrix]
    exact (hf_c1.differentiableAt one_ne_zero).hasFDerivAt
  refine continuousIndirectLyapunov_las (mem_equilibriumSet_iff.mp hu_mem) hf' fun z hz ↦ ?_
  rw [(re_and_norm_sq_of_mem_eigenvalueSet_ppCoexistEq hz).1]
  norm_num

/-- Exact locally asymptotically stable equilibrium set
`stableEquilibriumSet ppTestVec = {ppCoexistEq}`. -/
theorem stableEquilibriumSet_ppTestVec : stableEquilibriumSet ppTestVec = {ppCoexistEq} := by
  ext u
  rw [mem_stableEquilibriumSet_iff, ← mem_equilibriumSet_iff, equilibriumSet_ppTestVec]
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl, hlas⟩
    · exact False.elim
        (not_isLyapunovStable_predatorPreyVec_zero 6 5 7 hlas.isLyapunovStable)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, isLocallyAsymptoticallyStable_ppTestVec_ppCoexistEq⟩

/-- Exact nonnegative-orthant locally asymptotically stable equilibrium set
`stableEquilibriumSetOn ppTestVec (ODE.nonnegOrthant (Fin 2)) = {ppCoexistEq}`. -/
theorem stableEquilibriumSetOn_ppTestVec_nonnegOrthant :
    stableEquilibriumSetOn ppTestVec (ODE.nonnegOrthant (Fin 2)) = {ppCoexistEq} := by
  ext u
  rw [mem_stableEquilibriumSetOn_iff, and_assoc, ← mem_stableEquilibriumSet_iff,
    stableEquilibriumSet_ppTestVec]
  simp only [mem_singleton_iff]
  exact ⟨fun ⟨_, hu⟩ ↦ hu, fun h ↦ h.symm ▸ ⟨ppCoexistEq_mem_nonnegOrthant, rfl⟩⟩

/-- Exact positivity threshold `mP (max (6 - 1) 5) = 5` for `ppTestVec`. -/
theorem mP_ppTestVec : mP (max (6 - 1 : ℝ) 5) = 5 := by
  rw [predatorPreyVec_mP_eq 6 (by norm_num)]; norm_num

private lemma lasSpectrum_ppTestVec_eq :
    lasSpectrum ppTestVec = eigenvalueSet (jacobianMatrix ppTestVec ppCoexistEq) := by
  ext z
  rw [mem_lasSpectrum_iff, stableEquilibriumSet_ppTestVec]
  simp

/-- Exact stability threshold `mS ppTestVec = 5`. -/
theorem mS_ppTestVec : mS ppTestVec = 5 := by
  rw [mS_def, mSOn_def, lasSpectrumOn_univ, lasSpectrum_ppTestVec_eq]
  have himg : ((fun z : ℂ ↦ -‖z‖ ^ 2 / (2 * z.re)) ''
      eigenvalueSet (jacobianMatrix ppTestVec ppCoexistEq)) = {5} := by
    ext r
    rw [mem_image, mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact (re_and_norm_sq_of_mem_eigenvalueSet_ppCoexistEq hz).2.2
    · rw [hr]
      refine ⟨(-5 / 84 : ℂ) + Complex.I * (Real.sqrt 4175 / 84), ?_, ?_⟩
      · rw [eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq]
        exact mem_insert _ _
      · exact (re_and_norm_sq_of_mem_eigenvalueSet_ppCoexistEq (by
          rw [eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq]; exact mem_insert _ _)).2.2
  rw [himg, csSup_singleton]

/-- Exact nonnegative-orthant stability threshold
`mSOn ppTestVec (ODE.nonnegOrthant (Fin 2)) = 5`. -/
theorem mSOn_ppTestVec_nonnegOrthant : mSOn ppTestVec (ODE.nonnegOrthant (Fin 2)) = 5 := by
  have hspec : lasSpectrumOn ppTestVec (ODE.nonnegOrthant (Fin 2)) = lasSpectrum ppTestVec := by
    ext z
    rw [mem_lasSpectrumOn_iff, mem_lasSpectrum_iff,
      stableEquilibriumSetOn_ppTestVec_nonnegOrthant, stableEquilibriumSet_ppTestVec]
  rw [mSOn_def, hspec, ← lasSpectrumOn_univ, ← mSOn_def, mSOn_univ, mS_ppTestVec]

/-- Combined NSFD threshold `max (mP (max (6 - 1) 5)) (mS ppTestVec) = 5`. -/
theorem max_mP_mS_ppTestVec : max (mP (max (6 - 1 : ℝ) 5)) (mS ppTestVec) = 5 := by
  rw [mP_ppTestVec, mS_ppTestVec, max_self]

/-- Exact nonstandard Euler positivity step-size threshold
`phiP (max (6 - 1) 5) = ENNReal.ofReal (1 / 5)`. -/
theorem phiP_ppTestVec : phiP (max (6 - 1 : ℝ) 5) = ENNReal.ofReal (1 / 5) := by
  rw [predatorPreyVec_phiP_eq 6 (by norm_num)]; norm_num

/-- Exact nonstandard Euler stability step-size threshold
`phiS ppTestVec = ENNReal.ofReal (1 / 5)`. -/
theorem phiS_ppTestVec : phiS ppTestVec = ENNReal.ofReal (1 / 5) := by
  have hc2 : SatisfiesConditionC2 ppTestVec :=
    predatorPreyVec_satisfiesConditionC2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_c1 : ∀ y ∈ equilibriumSet ppTestVec, ContDiffAt ℝ 1 ppTestVec y := fun y hy ↦
    contDiffAt_predatorPreyVec_of_mem_equilibriumSet (by norm_num) hy
  have hne : (lasSpectrum ppTestVec).Nonempty := by
    rw [lasSpectrum_ppTestVec_eq, eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq]
    exact insert_nonempty _ _
  rw [phiS_eq_ofReal_inv_mS hc2 hf_c1 hne, mS_ppTestVec, one_div]

/-- Combined nonstandard Euler step-size threshold
`min (phiP (max (6 - 1) 5)) (phiS ppTestVec) = ENNReal.ofReal (1 / 5)`. -/
theorem min_phiP_phiS_ppTestVec :
    min (phiP (max (6 - 1 : ℝ) 5)) (phiS ppTestVec) = ENNReal.ofReal (1 / 5) := by
  rw [phiP_ppTestVec, phiS_ppTestVec, min_self]

/-- **NSFD dynamic consistency for `ppTestVec`**: for any positive denominator `phi` and any
`m ≥ 5`, `nsfdStep ppTestVec m phi` preserves positivity and local asymptotic stability for all
step sizes `Δt > 0`. -/
theorem nsfd_ppTestVec_dynamic_consistency {m : ℝ} {phi : ℝ → ℝ}
    (hphi : IsPositiveDenominator phi) (hm : 5 ≤ m) :
    PreservesPositivity (nsfdStep ppTestVec m phi) ∧
      PreservesLAS ppTestVec (nsfdStep ppTestVec m phi) := by
  have hc1 : SatisfiesConditionC1 ppTestVec (max (6 - 1 : ℝ) 5) :=
    predatorPreyVec_satisfiesConditionC1 (by norm_num) (by norm_num)
  have hc2 : SatisfiesConditionC2 ppTestVec :=
    predatorPreyVec_satisfiesConditionC2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_c1 : ∀ y ∈ equilibriumSet ppTestVec, ContDiffAt ℝ 1 ppTestVec y := fun y hy ↦
    contDiffAt_predatorPreyVec_of_mem_equilibriumSet (by norm_num) hy
  exact ⟨nsfd_preservesPositivity hc1 hphi (mP_ppTestVec.le.trans hm),
    nsfd_preservesLAS hc2 hf_c1 hphi (mS_ppTestVec.le.trans hm)⟩

/-- **NSFD dynamic consistency at `m = 51 / 10` (`5.1`)**: for any positive denominator `phi`
(including `phi = id`), `nsfdStep ppTestVec (51 / 10) phi` preserves positivity and local
asymptotic stability for all `Δt > 0`. -/
theorem nsfd_ppTestVec_dynamic_consistency_51_div_10 {phi : ℝ → ℝ}
    (hphi : IsPositiveDenominator phi) :
    PreservesPositivity (nsfdStep ppTestVec (51 / 10) phi) ∧
      PreservesLAS ppTestVec (nsfdStep ppTestVec (51 / 10) phi) :=
  nsfd_ppTestVec_dynamic_consistency hphi (by norm_num)

/-- **Nonstandard Euler dynamic consistency with `expDenominator τ` (`τ > 5`)**: for every
`τ > 5`, `expDenominator τ` is an asymptotic denominator and `nonstandardEulerStep ppTestVec
(expDenominator τ)` preserves positivity and local asymptotic stability for all `Δt > 0`. -/
theorem nonstandardEuler_ppTestVec_expDenominator_dynamic_consistency {τ : ℝ} (hτ : 5 < τ) :
    IsAsymptoticDenominator (expDenominator τ) ∧
      PreservesPositivity (nonstandardEulerStep ppTestVec (expDenominator τ)) ∧
      PreservesLAS ppTestVec (nonstandardEulerStep ppTestVec (expDenominator τ)) := by
  have hτ_pos : 0 < τ := by linarith
  obtain ⟨hasymp, hlt⟩ := isAsymptoticDenominator_expDenominator hτ_pos
  have hphi_pos : IsPositiveDenominator (expDenominator τ) :=
    (isAsymptoticDenominator_iff.mp hasymp).1
  have hc1 : SatisfiesConditionC1 ppTestVec (max (6 - 1 : ℝ) 5) :=
    predatorPreyVec_satisfiesConditionC1 (by norm_num) (by norm_num)
  have hc2 : SatisfiesConditionC2 ppTestVec :=
    predatorPreyVec_satisfiesConditionC2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_c1 : ∀ y ∈ equilibriumSet ppTestVec, ContDiffAt ℝ 1 ppTestVec y := fun y hy ↦
    contDiffAt_predatorPreyVec_of_mem_equilibriumSet (by norm_num) hy
  have hbound : ∀ dt > 0, ENNReal.ofReal (expDenominator τ dt) < ENNReal.ofReal (1 / 5) := by
    intro dt hdt
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hinv : τ⁻¹ < 1 / 5 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hτ
    exact (hlt dt hdt).trans hinv
  refine ⟨hasymp,
    nonstandardEuler_preservesPositivity hc1 hphi_pos fun dt hdt ↦ ?_,
    nonstandardEuler_preservesLAS hc2 hf_c1 hphi_pos fun dt hdt ↦ ?_⟩
  · rw [phiP_ppTestVec]; exact hbound dt hdt
  · rw [phiS_ppTestVec]; exact hbound dt hdt

/-- **Standard Euler instability above the step-size threshold `1 / 5`**: for every `Δt > 1 / 5`,
the standard Euler scheme `nonstandardEulerStep ppTestVec id Δt` is Lyapunov unstable at the
coexistence equilibrium `ppCoexistEq`. -/
theorem standardEuler_ppTestVec_unstable_of_gt_one_fifth {dt : ℝ} (hdt : 1 / 5 < dt) :
    ¬ Dynamics.IsDiscreteLyapunovStable (nonstandardEulerStep ppTestVec id dt) ppCoexistEq := by
  have hdt_pos : 0 < dt := by linarith
  have hu_mem : ppCoexistEq ∈ equilibriumSet ppTestVec := by
    rw [equilibriumSet_ppTestVec]; exact mem_insert_of_mem 0 (mem_singleton ppCoexistEq)
  have hf0 : ppTestVec ppCoexistEq = 0 := mem_equilibriumSet_iff.mp hu_mem
  have hg0 : nonstandardEulerStep ppTestVec id dt ppCoexistEq = ppCoexistEq :=
    (nonstandardEulerStep_eq_self_iff hdt_pos.ne').mpr hf0
  have hf_c1 : ContDiffAt ℝ 1 ppTestVec ppCoexistEq :=
    contDiffAt_predatorPreyVec_of_mem_equilibriumSet (by norm_num) hu_mem
  set J : Matrix (Fin 2) (Fin 2) ℝ := jacobianMatrix ppTestVec ppCoexistEq
  have hfJ : HasFDerivAt ppTestVec (Matrix.toEuclideanCLM (𝕜 := ℝ) J) ppCoexistEq := by
    rw [toEuclideanCLM_jacobianMatrix]
    exact (hf_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hgJ : HasFDerivAt (nonstandardEulerStep ppTestVec id dt)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + id dt • J)) ppCoexistEq :=
    hasFDerivAt_nonstandardEulerStep id dt hfJ
  let z₀ : ℂ := (-5 / 84 : ℂ) + Complex.I * (Real.sqrt 4175 / 84)
  have hz₀ : z₀ ∈ eigenvalueSet J := by
    change z₀ ∈ eigenvalueSet (jacobianMatrix ppTestVec ppCoexistEq)
    rw [eigenvalueSet_jacobianMatrix_ppTestVec_ppCoexistEq]
    exact mem_insert _ _
  obtain ⟨hre, hnsq, _⟩ := re_and_norm_sq_of_mem_eigenvalueSet_ppCoexistEq hz₀
  have hμ_mem : 1 + (dt : ℂ) * z₀ ∈ eigenvalueSet (1 + id dt • J) :=
    (mem_eigenvalueSet_iff_one_add_mul_mem (Φ := id dt) hdt_pos.ne').mp hz₀
  have hμ_gt : 1 < ‖1 + (dt : ℂ) * z₀‖ := by
    have hsq : 1 ^ 2 < ‖1 + (dt : ℂ) * z₀‖ ^ 2 := by
      rw [norm_sq_one_add_mul_eigenvalue dt z₀, one_pow, hre, hnsq]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  exact discreteIndirectLyapunov_unstable hg0 hgJ ⟨1 + (dt : ℂ) * z₀, hμ_mem, hμ_gt⟩

/-- **Standard Euler instability at `Δt = 1 / 4` (`0.25`)**: the standard Euler scheme fails to
preserve the local asymptotic stability of `ppCoexistEq` at step size `Δt = 1 / 4`. -/
theorem standardEuler_ppTestVec_unstable_quarter :
    ¬ Dynamics.IsDiscreteLyapunovStable (nonstandardEulerStep ppTestVec id (1 / 4)) ppCoexistEq :=
  standardEuler_ppTestVec_unstable_of_gt_one_fifth (by norm_num)

end ConcreteBenchmark

end Papers.arxiv_2311_15641
