module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. R. Yusupov, M. Ehrhardt, Kh. Sh.
   Matyokubov, D. U. Matrasulov, "Driven transparent quantum graphs", arXiv:2312.01448 (v1),
   https://arxiv.org/abs/2312.01448v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantCoeffODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_01448.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectrum of the Driven Quantum Star Graph with Transparent Vertex

Formalization of the general spectral theory in Section 4 of `arXiv:2312.01448v1` on the finite
`N`-bond star metric graph `finiteStarGraph L hL` with generalized continuity (`bc1`), current
conservation (`bc2`), and Dirichlet boundary conditions at the outer vertices:

1. **Eigenfunction ansatz and secular equation (`eq::sf`)**: `starEigenfun`, `secularFunction`,
   `IsStarEigenpair`, verification of `-y'' = k^2 y`, edge Dirichlet conditions, vertex
   continuity `bc1`, and equivalence of vertex current conservation `bc2` with
   `secularFunction α L k = 0`.
2. **Repaired $L^2$-normalization and Eq. (459) erratum**: `starNormFactor`, exact normalization
   `starEigenfun_l2_norm_eq_one` on `finiteStarGraph L hL`, on-shell coincidence with the paper's
   expression at secular roots, and `paper_normalization_eq459_erratum` exhibiting explicit
   counterexamples to Eq. (459).
3. **Complete spectral classification**: ODE reduction `solvesRealHelmholtz1D_dirichlet_eq` via
   `ODE.contDiff_and_realPolyDiffOp_X_sq_add_one_eq_zero_iff`, exact secular equivalence away
   from Dirichlet poles (`isStarEigenvalue_iff_of_sin_ne_zero`), non-existence at simple
   Dirichlet poles (`not_isStarEigenvalue_of_unique_sin_eq_zero`), and existence of supported
   modes at degenerate poles (`isStarEigenvalue_of_two_sin_eq_zero`).
4. **Pole-to-pole monotonicity and root uniqueness**: `hasDerivAt_secularFunction`,
   `continuousOn_secularFunction`, `strictAntiOn_secularFunction`,
   `existsUnique_secular_root_Icc`, and `existsUnique_secular_root_Ioo_bracket` (the 3-bond
   benchmark and Table 2 analysis continue in `Papers.arxiv-2312.01448.StarExamples`).

## Main declarations

* `Papers.arxiv_2312_01448.starEigenfun`, `Papers.arxiv_2312_01448.secularFunction`,
  `Papers.arxiv_2312_01448.IsStarEigenpair`
* `Papers.arxiv_2312_01448.starNormFactor`, `Papers.arxiv_2312_01448.paperStarNormFactor`,
  `Papers.arxiv_2312_01448.starEigenfun_l2_norm_eq_one`,
  `Papers.arxiv_2312_01448.paper_normalization_eq459_erratum`
* `Papers.arxiv_2312_01448.solvesRealHelmholtz1D_dirichlet_eq`,
  `Papers.arxiv_2312_01448.isStarEigenvalue_iff_of_sin_ne_zero`,
  `Papers.arxiv_2312_01448.not_isStarEigenvalue_of_unique_sin_eq_zero`,
  `Papers.arxiv_2312_01448.isStarEigenvalue_of_two_sin_eq_zero`
* `Papers.arxiv_2312_01448.strictAntiOn_secularFunction`,
  `Papers.arxiv_2312_01448.existsUnique_secular_root_Icc`,
  `Papers.arxiv_2312_01448.existsUnique_secular_root_Ioo_bracket`

## Source correspondence

* `main.tex` (`arXiv:2312.01448v1`), Section 4 (`sec:4`),
  lines 449-473 (eigenfunction ansatz, Eq. (459), and secular equation `eq::sf`).

## Formalization Notes

* Section 4's title refers to a driven star graph while solving the undriven (`V = 0`)
  equation `se`.
* Eq. (459) omits `1 / (2 k_n)` and writes `+` instead of `-` (`paper_normalization_eq459_erratum`,
  while coinciding on-shell at secular roots by
  `starNormFactor_eq_paperStarNormFactor_of_secular_zero`).
-/

public section

namespace Papers.arxiv_2312_01448

open Finset
open scoped ContDiff

/-! ### 1. Eigenfunction Ansatz and Secular Equation -/

/-- Shifted Dirichlet eigenfunction ansatz on bond `j` of the finite `N`-bond star graph:
`Ψ_j(x) = C / (α_j sin(k L_j)) * sin(k (L_j - x))`. -/
noncomputable def starEigenfun {N : ℕ} (α L : Fin N → ℝ) (k C : ℝ) (j : Fin N) (x : ℝ) : ℝ :=
  C / (α j * Real.sin (k * L j)) * Real.sin (k * (L j - x))

/-- Unapplied definitional unfolding of `starEigenfun`. -/
theorem starEigenfun_def {N : ℕ} (α L : Fin N → ℝ) (k C : ℝ) :
    starEigenfun α L k C = fun j x ↦ C / (α j * Real.sin (k * L j)) * Real.sin (k * (L j - x)) :=
  funext fun j ↦ funext fun x ↦ starEigenfun.eq_1 α L k C j x

/-- Pointwise evaluation formula for `starEigenfun`. -/
@[simp]
theorem starEigenfun_apply {N : ℕ} (α L : Fin N → ℝ) (k C : ℝ) (j : Fin N) (x : ℝ) :
    starEigenfun α L k C j x = C / (α j * Real.sin (k * L j)) * Real.sin (k * (L j - x)) :=
  starEigenfun.eq_1 α L k C j x

/-- Secular function `∑_{j=1}^N (α_j^2 tan(k L_j))⁻¹` from Eq. `eq::sf`. -/
noncomputable def secularFunction {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) : ℝ :=
  ∑ j : Fin N, (α j ^ 2 * Real.tan (k * L j))⁻¹

/-- Unapplied definitional unfolding of `secularFunction`. -/
theorem secularFunction_def {N : ℕ} (α L : Fin N → ℝ) :
    secularFunction α L = fun k ↦ ∑ j : Fin N, (α j ^ 2 * Real.tan (k * L j))⁻¹ :=
  funext fun k ↦ secularFunction.eq_1 α L k

/-- Pointwise evaluation formula for `secularFunction`. -/
@[simp]
theorem secularFunction_apply {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) :
    secularFunction α L k = ∑ j : Fin N, (α j ^ 2 * Real.tan (k * L j))⁻¹ :=
  secularFunction.eq_1 α L k

/-- Eigenpair predicate on the `N`-bond finite star graph: each bond function solves
`-y'' = k^2 y` with outer Dirichlet condition `ψ_j(L_j) = 0`, central vertex continuity `bc1`
and current conservation `bc2`, and nontrivial support on at least one bond `[0, L_j]`. -/
def IsStarEigenpair {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) (ψ : Fin N → ℝ → ℝ) : Prop :=
  (∀ j, SolvesRealHelmholtz1D k (ψ j)) ∧
    (∀ j, ψ j (L j) = 0) ∧
    SatisfiesRealContinuity α ψ ∧
    SatisfiesRealCurrentConservation α ψ ∧
    (∃ j, ∃ x ∈ Set.Icc 0 (L j), ψ j x ≠ 0)

/-- Definitional unfolding of `IsStarEigenpair`. -/
theorem isStarEigenpair_def {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) (ψ : Fin N → ℝ → ℝ) :
    IsStarEigenpair α L k ψ =
      ((∀ j, SolvesRealHelmholtz1D k (ψ j)) ∧
        (∀ j, ψ j (L j) = 0) ∧
        SatisfiesRealContinuity α ψ ∧
        SatisfiesRealCurrentConservation α ψ ∧
        (∃ j, ∃ x ∈ Set.Icc 0 (L j), ψ j x ≠ 0)) :=
  IsStarEigenpair.eq_1 α L k ψ

/-- Characterization lemma for `IsStarEigenpair`. -/
@[simp]
theorem isStarEigenpair_iff {N : ℕ} {α L : Fin N → ℝ} {k : ℝ} {ψ : Fin N → ℝ → ℝ} :
    IsStarEigenpair α L k ψ ↔
      (∀ j, SolvesRealHelmholtz1D k (ψ j)) ∧
        (∀ j, ψ j (L j) = 0) ∧
        SatisfiesRealContinuity α ψ ∧
        SatisfiesRealCurrentConservation α ψ ∧
        (∃ j, ∃ x ∈ Set.Icc 0 (L j), ψ j x ≠ 0) := by
  rw [isStarEigenpair_def]

private lemma hasDerivAt_sin_shift (c k L₀ x : ℝ) :
    HasDerivAt (fun t ↦ c * Real.sin (k * (L₀ - t)))
      (-c * k * Real.cos (k * (L₀ - x))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * (L₀ - t)) (-k) x := by
    simpa [mul_neg, mul_one] using ((hasDerivAt_id x).const_sub L₀).const_mul k
  have hsin := hlin.sin
  simpa [mul_comm, mul_left_comm, mul_assoc] using hsin.const_mul c

private lemma hasDerivAt_neg_cos_shift (c k L₀ x : ℝ) :
    HasDerivAt (fun t ↦ -c * k * Real.cos (k * (L₀ - t)))
      (-c * k ^ 2 * Real.sin (k * (L₀ - x))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * (L₀ - t)) (-k) x := by
    simpa [mul_neg, mul_one] using ((hasDerivAt_id x).const_sub L₀).const_mul k
  have hcos := (hlin.cos).const_mul (-c * k)
  convert hcos using 1
  ring

private lemma solvesRealHelmholtz1D_sin_shift (c k L₀ : ℝ) :
    SolvesRealHelmholtz1D k (fun x ↦ c * Real.sin (k * (L₀ - x))) := by
  rw [solvesRealHelmholtz1D_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ c * Real.sin (k * (L₀ - x))) := by fun_prop
    exact hcd.of_le (by simp)
  · have h1 : deriv (fun t ↦ c * Real.sin (k * (L₀ - t))) =
        fun t ↦ -c * k * Real.cos (k * (L₀ - t)) := by
      ext t; exact (hasDerivAt_sin_shift c k L₀ t).deriv
    rw [h1, (hasDerivAt_neg_cos_shift c k L₀ x).deriv]
    ring

/-- Every bond component of `starEigenfun` solves `-y'' = k^2 y`. -/
theorem starEigenfun_solvesRealHelmholtz1D {N : ℕ} (α L : Fin N → ℝ) (k C : ℝ) (j : Fin N) :
    SolvesRealHelmholtz1D k (starEigenfun α L k C j) := by
  simpa [starEigenfun_def] using
    solvesRealHelmholtz1D_sin_shift (C / (α j * Real.sin (k * L j))) k (L j)

/-- Every bond component of `starEigenfun` satisfies the outer Dirichlet condition at `L j`. -/
theorem starEigenfun_dirichlet {N : ℕ} (α L : Fin N → ℝ) (k C : ℝ) (j : Fin N) :
    starEigenfun α L k C j (L j) = 0 := by
  simp [starEigenfun_apply]

/-- Away from Dirichlet poles and degenerate vertex weights, `starEigenfun` automatically
satisfies generalized vertex continuity `bc1`. -/
theorem starEigenfun_bc1 {N : ℕ} {α L : Fin N → ℝ} {k C : ℝ}
    (hα : ∀ j, α j ≠ 0) (hsin : ∀ j, Real.sin (k * L j) ≠ 0) :
    SatisfiesRealContinuity α (starEigenfun α L k C) := by
  rw [satisfiesRealContinuity_iff]
  intro j₁ j₂
  have hval : ∀ j, α j * starEigenfun α L k C j 0 = C := fun j ↦ by
    simp only [starEigenfun_apply, sub_zero]
    field_simp [hα j, hsin j]
  rw [hval j₁, hval j₂]

/-- Exact derivative of `starEigenfun` at `x = 0`. -/
theorem starEigenfun_deriv_zero {N : ℕ} (α L : Fin N → ℝ) (k C : ℝ) (j : Fin N) :
    deriv (starEigenfun α L k C j) 0 =
      -(C * k * Real.cos (k * L j)) / (α j * Real.sin (k * L j)) := by
  have hfun : starEigenfun α L k C j =
      fun x ↦ (C / (α j * Real.sin (k * L j))) * Real.sin (k * (L j - x)) :=
    funext fun x ↦ starEigenfun_apply α L k C j x
  rw [hfun, (hasDerivAt_sin_shift (C / (α j * Real.sin (k * L j))) k (L j) 0).deriv, sub_zero]
  ring

/-- Away from Dirichlet poles and for `k ≠ 0`, `C ≠ 0`, vertex current conservation `bc2` for
`starEigenfun` is equivalent to the secular equation `secularFunction α L k = 0`. -/
theorem starEigenfun_bc2_iff {N : ℕ} {α L : Fin N → ℝ} {k C : ℝ}
    (hk : k ≠ 0) (hC : C ≠ 0) (hα : ∀ j, α j ≠ 0) (hsin : ∀ j, Real.sin (k * L j) ≠ 0) :
    SatisfiesRealCurrentConservation α (starEigenfun α L k C) ↔ secularFunction α L k = 0 := by
  rw [satisfiesRealCurrentConservation_iff, secularFunction_apply]
  have hsum : (∑ j : Fin N, (α j)⁻¹ * deriv (starEigenfun α L k C j) 0) =
      -(C * k) * ∑ j : Fin N, (α j ^ 2 * Real.tan (k * L j))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [starEigenfun_deriv_zero, Real.tan_eq_sin_div_cos, mul_inv, inv_div]
    have hαj : α j ≠ 0 := hα j
    have hsj : Real.sin (k * L j) ≠ 0 := hsin j
    field_simp [hαj, hsj]
  rw [hsum, mul_eq_zero, neg_eq_zero, mul_eq_zero]
  exact or_iff_right (mt (Or.resolve_left · hC) hk)

/-- Compatibility bridge between `starEigenfun` and `rescaledFiniteStarFun` on
`finiteStarGraph L hL`: along every edge `j` and `t ∈ [0, L j]`, the assembled graph function
equals `C * sin(k * (L j - t)) / sin(k * L j)`. -/
theorem rescaledFiniteStarFun_starEigenfun_edgeMap {N : ℕ} {α L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (hα : ∀ j, α j ≠ 0) {k C : ℝ} (hsin : ∀ j, Real.sin (k * L j) ≠ 0)
    (j : Fin N) {t : ℝ} (ht : t ∈ Set.Icc 0 (L j)) :
    rescaledFiniteStarFun L hL α (starEigenfun α L k C) ((finiteStarGraph L hL).edgeMap j t) =
      C / Real.sin (k * L j) * Real.sin (k * (L j - t)) := by
  rw [rescaledFiniteStarFun_edgeMap (starEigenfun_bc1 hα hsin) j ht, starEigenfun_apply]
  have hαj : α j ≠ 0 := hα j
  have hsj : Real.sin (k * L j) ≠ 0 := hsin j
  field_simp [hαj, hsj]

/-! ### 2. Repaired $L^2$-Normalization and Eq. (459) Erratum -/

/-- Repaired $L^2$-normalization coefficient `starNormFactor` on `finiteStarGraph L hL`:
`√2 * (∑_j (L_j - sin(2 k L_j) / (2 k)) / (α_j^2 sin^2(k L_j)))^(-1/2)`. -/
noncomputable def starNormFactor {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) : ℝ :=
  Real.sqrt 2 *
    (∑ j : Fin N,
      (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) ^
      (-(1 / 2 : ℝ))

/-- Unapplied definitional unfolding of `starNormFactor`. -/
theorem starNormFactor_def {N : ℕ} (α L : Fin N → ℝ) :
    starNormFactor α L = fun k ↦
      Real.sqrt 2 *
        (∑ j : Fin N,
          (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) ^
          (-(1 / 2 : ℝ)) :=
  funext fun k ↦ starNormFactor.eq_1 α L k

/-- Pointwise evaluation formula for `starNormFactor`. -/
@[simp]
theorem starNormFactor_apply {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) :
    starNormFactor α L k =
      Real.sqrt 2 *
        (∑ j : Fin N,
          (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) ^
          (-(1 / 2 : ℝ)) :=
  starNormFactor.eq_1 α L k

/-- Exact integral `∫₀^{L₀} sin^2(k (L₀ - x)) dx = (L₀ - sin(2 k L₀) / (2 k)) / 2` for `k ≠ 0`. -/
theorem intervalIntegral_sin_shift_sq {k L₀ : ℝ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..L₀, Real.sin (k * (L₀ - x)) ^ 2 =
      (L₀ - Real.sin (2 * k * L₀) / (2 * k)) / 2 := by
  let F : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (2 * k * (L₀ - x)) / (4 * k)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L₀, HasDerivAt F (Real.sin (k * (L₀ - x)) ^ 2) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * k * (L₀ - t)) (-(2 * k)) x := by
      simpa [mul_neg, mul_one] using ((hasDerivAt_id x).const_sub L₀).const_mul (2 * k)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * k * (L₀ - t)) / (4 * k))
        ((Real.cos (2 * k * (L₀ - x)) * (-(2 * k))) / (4 * k)) x :=
      hlin.sin.div_const (4 * k)
    have hF_raw : HasDerivAt (fun x ↦ x / 2 + Real.sin (2 * k * (L₀ - x)) / (4 * k))
        (1 / 2 + Real.cos (2 * k * (L₀ - x)) * -(2 * k) / (4 * k)) x :=
      ((hasDerivAt_id' x).div_const 2).fun_add hsin
    have hF : HasDerivAt F (Real.sin (k * (L₀ - x)) ^ 2) x := by
      dsimp only [F]
      convert hF_raw using 1
      rw [show 2 * k * (L₀ - x) = 2 * (k * (L₀ - x)) by ring, Real.cos_two_mul_eq_one_sub]
      field_simp [hk]
      ring
    exact hF
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin (k * (L₀ - x)) ^ 2)
      MeasureTheory.volume 0 L₀ :=
    ((Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))).pow
      2).intervalIntegrable 0 L₀
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  field_simp [hk]
  ring

private lemma starNormFactor_sum_pos {N : ℕ} {α L : Fin N → ℝ} {k : ℝ}
    (hN : 0 < N) (hk : k ≠ 0) (hL : ∀ j, 0 < L j) (hα : ∀ j, α j ≠ 0)
    (hsin : ∀ j, Real.sin (k * L j) ≠ 0) :
    0 < ∑ j : Fin N,
      (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2) := by
  have hterm : ∀ j : Fin N,
      0 < (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2) := by
    intro j
    have hu : 2 * k * L j ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hk) (hL j).ne'
    have habs : |Real.sin (2 * k * L j)| < |2 * k * L j| := Real.abs_sin_lt_abs hu
    have hdiv : Real.sin (2 * k * L j) / (2 * k) < L j := by
      have h1 : |Real.sin (2 * k * L j) / (2 * k)| < L j := by
        rw [abs_mul, abs_of_pos (hL j)] at habs
        rw [abs_div, div_lt_iff₀ (abs_pos.mpr (mul_ne_zero two_ne_zero hk)), mul_comm (L j) _]
        exact habs
      exact lt_of_le_of_lt (le_abs_self _) h1
    exact div_pos (sub_pos.mpr hdiv)
      (mul_pos (sq_pos_of_ne_zero (hα j)) (sq_pos_of_ne_zero (hsin j)))
  exact Finset.sum_pos (fun j _ ↦ hterm j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Positivity of the repaired normalization coefficient `starNormFactor`. -/
theorem starNormFactor_pos {N : ℕ} {α L : Fin N → ℝ} {k : ℝ}
    (hN : 0 < N) (hk : k ≠ 0) (hL : ∀ j, 0 < L j) (hα : ∀ j, α j ≠ 0)
    (hsin : ∀ j, Real.sin (k * L j) ≠ 0) :
    0 < starNormFactor α L k := by
  rw [starNormFactor_apply]
  exact mul_pos (Real.sqrt_pos.mpr two_pos)
    (Real.rpow_pos_of_pos (starNormFactor_sum_pos hN hk hL hα hsin) _)

/-- Exact $L^2$-normalization on `finiteStarGraph L hL`: the eigenfunction with coefficient
`starNormFactor α L k` has total squared $L^2$-norm equal to `1`. -/
theorem starEigenfun_l2_norm_eq_one {N : ℕ} {α L : Fin N → ℝ} {k : ℝ}
    (hN : 0 < N) (hk : k ≠ 0) (hL : ∀ j, 0 < L j) (hα : ∀ j, α j ≠ 0)
    (hsin : ∀ j, Real.sin (k * L j) ≠ 0) :
    ∑ j : Fin N, ∫ x in (0 : ℝ)..((finiteStarGraph L hL).edgeLen j),
      (starEigenfun α L k (starNormFactor α L k) j x) ^ 2 = 1 := by
  set C := starNormFactor α L k
  set S := ∑ j : Fin N,
    (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)
  have hS : 0 < S := starNormFactor_sum_pos hN hk hL hα hsin
  have hsum : (∑ j : Fin N, ∫ x in (0 : ℝ)..((finiteStarGraph L hL).edgeLen j),
      (starEigenfun α L k C j x) ^ 2) = C ^ 2 / 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finiteStarGraph_edgeLen]
    have hfun : (fun x : ℝ ↦ (starEigenfun α L k C j x) ^ 2) =
        fun x : ℝ ↦ (C ^ 2 / (α j ^ 2 * Real.sin (k * L j) ^ 2)) *
          Real.sin (k * (L j - x)) ^ 2 := by
      ext x; simp only [starEigenfun_apply]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_sin_shift_sq hk]
    ring
  rw [hsum]
  have hCsq : C ^ 2 = 2 * S⁻¹ := by
    have hCeq : C = Real.sqrt 2 * S ^ (-(1 / 2 : ℝ)) := starNormFactor_apply α L k
    rw [hCeq, mul_pow, Real.sq_sqrt two_pos.le, ← Real.rpow_two, ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one]
  rw [hCsq]
  have hSne : S ≠ 0 := hS.ne'
  field_simp [hSne]

/-- Paper's printed normalization coefficient from Eq. (459) of `arXiv:2312.01448v1`:
`√2 * (∑_j (L_j + sin(2 k L_j)) / (α_j^2 sin^2(k L_j)))^(-1/2)`. -/
noncomputable def paperStarNormFactor {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) : ℝ :=
  Real.sqrt 2 *
    (∑ j : Fin N, (L j + Real.sin (2 * k * L j)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) ^
      (-(1 / 2 : ℝ))

/-- Unapplied definitional unfolding of `paperStarNormFactor`. -/
theorem paperStarNormFactor_def {N : ℕ} (α L : Fin N → ℝ) :
    paperStarNormFactor α L = fun k ↦
      Real.sqrt 2 *
        (∑ j : Fin N, (L j + Real.sin (2 * k * L j)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) ^
          (-(1 / 2 : ℝ)) :=
  funext fun k ↦ paperStarNormFactor.eq_1 α L k

/-- Pointwise evaluation formula for `paperStarNormFactor`. -/
@[simp]
theorem paperStarNormFactor_apply {N : ℕ} (α L : Fin N → ℝ) (k : ℝ) :
    paperStarNormFactor α L k =
      Real.sqrt 2 *
        (∑ j : Fin N, (L j + Real.sin (2 * k * L j)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) ^
          (-(1 / 2 : ℝ)) :=
  paperStarNormFactor.eq_1 α L k

/-- On-shell coincidence at genuine secular roots: whenever `secularFunction α L k = 0` (with
`k ≠ 0`, `α_j ≠ 0`, `sin(k L_j) ≠ 0`), the `sin(2 k L_j) / (α_j^2 sin^2(k L_j))` sum equals
`2 * secularFunction α L k = 0`, so both `starNormFactor` and `paperStarNormFactor` evaluate to
`√2 * (∑_j L_j / (α_j^2 sin^2(k L_j)))^(-1/2)`. -/
theorem starNormFactor_eq_paperStarNormFactor_of_secular_zero {N : ℕ} {α L : Fin N → ℝ} {k : ℝ}
    (hk : k ≠ 0) (hα : ∀ j, α j ≠ 0) (hsin : ∀ j, Real.sin (k * L j) ≠ 0)
    (hsec : secularFunction α L k = 0) :
    starNormFactor α L k = paperStarNormFactor α L k := by
  have hosc : (∑ j : Fin N,
      Real.sin (2 * k * L j) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) = 0 := by
    have heq : (∑ j : Fin N,
        Real.sin (2 * k * L j) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) =
        2 * secularFunction α L k := by
      rw [secularFunction_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * k * L j = 2 * (k * L j) by ring, Real.sin_two_mul,
        Real.tan_eq_sin_div_cos, mul_inv, inv_div]
      have hαj : α j ≠ 0 := hα j
      have hsj : Real.sin (k * L j) ≠ 0 := hsin j
      field_simp [hαj, hsj]
    rw [heq, hsec, mul_zero]
  have hs1 : (∑ j : Fin N,
      (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) =
      ∑ j : Fin N, L j / (α j ^ 2 * Real.sin (k * L j) ^ 2) := by
    have hsplit : (∑ j : Fin N,
        (L j - Real.sin (2 * k * L j) / (2 * k)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) =
        (∑ j : Fin N, L j / (α j ^ 2 * Real.sin (k * L j) ^ 2)) -
          (2 * k)⁻¹ * ∑ j : Fin N,
            Real.sin (2 * k * L j) / (α j ^ 2 * Real.sin (k * L j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hk]
    rw [hsplit, hosc, mul_zero, sub_zero]
  have hs2 : (∑ j : Fin N,
      (L j + Real.sin (2 * k * L j)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) =
      ∑ j : Fin N, L j / (α j ^ 2 * Real.sin (k * L j) ^ 2) := by
    have hsplit : (∑ j : Fin N,
        (L j + Real.sin (2 * k * L j)) / (α j ^ 2 * Real.sin (k * L j) ^ 2)) =
        (∑ j : Fin N, L j / (α j ^ 2 * Real.sin (k * L j) ^ 2)) +
          ∑ j : Fin N, Real.sin (2 * k * L j) / (α j ^ 2 * Real.sin (k * L j) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_div]
    rw [hsplit, hosc, add_zero]
  rw [starNormFactor_apply, paperStarNormFactor_apply, hs1, hs2]

/-- **Eq. (459) erratum counterexample**: for general `(α, L, k)` satisfying the ansatz,
Dirichlet, and `bc1` conditions, the paper's normalization formula `paperStarNormFactor` fails to
produce unit $L^2$-norm. For `N = 1`, `L = ![1]`, `α = ![1]`:
1. at `k₁ = 3 π / 4`, `paperStarNormFactor α L k₁ = 0` and the $L^2$-norm is `0 ≠ 1`;
2. at `k₂ = π / 4`, the resulting $L^2$-norm is `(1 - 2 / π) / 2 ≠ 1`. -/
theorem paper_normalization_eq459_erratum :
    let L : Fin 1 → ℝ := ![1]
    let α : Fin 1 → ℝ := ![1]
    let k₁ : ℝ := 3 * Real.pi / 4
    let k₂ : ℝ := Real.pi / 4
    paperStarNormFactor α L k₁ = 0 ∧
      (∑ j : Fin 1, ∫ x in (0 : ℝ)..(L j),
        (starEigenfun α L k₁ (paperStarNormFactor α L k₁) j x) ^ 2) = 0 ∧
      (∑ j : Fin 1, ∫ x in (0 : ℝ)..(L j),
        (starEigenfun α L k₂ (paperStarNormFactor α L k₂) j x) ^ 2) = (1 - 2 / Real.pi) / 2 ∧
      ((1 - 2 / Real.pi) / 2 : ℝ) ≠ 1 := by
  let L : Fin 1 → ℝ := ![1]
  let α : Fin 1 → ℝ := ![1]
  let k₁ : ℝ := 3 * Real.pi / 4
  let k₂ : ℝ := Real.pi / 4
  have hk₁ : paperStarNormFactor α L k₁ = 0 := by
    have hsin2 : Real.sin (2 * k₁ * 1) = -1 := by
      have harg : 2 * k₁ * 1 = Real.pi / 2 + Real.pi := by simp only [k₁]; ring
      rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
    simp only [paperStarNormFactor_apply, Fin.sum_univ_one, L, α, Matrix.cons_val_zero]
    rw [hsin2]
    norm_num
  have hint₁ : (∑ j : Fin 1, ∫ x in (0 : ℝ)..(L j),
      (starEigenfun α L k₁ (paperStarNormFactor α L k₁) j x) ^ 2) = 0 := by
    rw [Fin.sum_univ_one, hk₁]
    simp [starEigenfun_apply]
  have hsin_pi4 : Real.sin (k₂ * 1) = Real.sqrt 2 / 2 := by
    have harg : k₂ * 1 = Real.pi / 4 := by simp only [k₂]; ring
    rw [harg, Real.sin_pi_div_four]
  have hk₂_fac : paperStarNormFactor α L k₂ = Real.sqrt 2 / 2 := by
    have hsin2 : Real.sin (2 * k₂ * 1) = 1 := by
      have harg : 2 * k₂ * 1 = Real.pi / 2 := by simp only [k₂]; ring
      rw [harg, Real.sin_pi_div_two]
    simp only [paperStarNormFactor_apply, Fin.sum_univ_one, L, α, Matrix.cons_val_zero]
    rw [hsin2, hsin_pi4]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num
    rw [one_pow, one_mul, hsq]
    have h4 : ((1 + 1 : ℝ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul two_pos.le]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hint₂ : (∑ j : Fin 1, ∫ x in (0 : ℝ)..(L j),
      (starEigenfun α L k₂ (paperStarNormFactor α L k₂) j x) ^ 2) = (1 - 2 / Real.pi) / 2 := by
    rw [Fin.sum_univ_one, hk₂_fac]
    have hfun : (fun x : ℝ ↦ (starEigenfun α L k₂ (Real.sqrt 2 / 2) 0 x) ^ 2) =
        fun x : ℝ ↦ Real.sin (k₂ * (L 0 - x)) ^ 2 := by
      ext x
      have hL0 : L 0 = 1 := rfl
      have hα0 : α 0 = 1 := rfl
      rw [starEigenfun_apply, hα0, one_mul, hL0, hsin_pi4, div_self (by positivity), one_mul]
    rw [hfun, intervalIntegral_sin_shift_sq (by simp [k₂, Real.pi_ne_zero])]
    have hL0 : L 0 = 1 := rfl
    have harg : 2 * k₂ * 1 = Real.pi / 2 := by simp only [k₂]; ring
    rw [hL0, harg, Real.sin_pi_div_two]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [k₂, hpi]
    ring
  have hne : ((1 - 2 / Real.pi) / 2 : ℝ) ≠ 1 := by
    have hpi := Real.pi_gt_three
    have hdiv : 2 / Real.pi > 0 := by positivity
    linarith
  exact ⟨hk₁, hint₁, hint₂, hne⟩

/-! ### 3. Complete Spectral Classification -/

/-- General solution of `-y'' = k^2 y` with outer Dirichlet condition `y(L₀) = 0` (`k ≠ 0`):
every `C^2` solution has the form `y(x) = c sin(k (L₀ - x))` for a unique `c ∈ ℝ`. -/
theorem solvesRealHelmholtz1D_dirichlet_eq {k L₀ : ℝ} (hk : k ≠ 0) {y : ℝ → ℝ}
    (hy : SolvesRealHelmholtz1D k y) (hdir : y L₀ = 0) :
    ∃ c : ℝ, ∀ x : ℝ, y x = c * Real.sin (k * (L₀ - x)) := by
  rw [solvesRealHelmholtz1D_iff] at hy
  rcases hy with ⟨hy_cd, hy_ode⟩
  let z : ℝ → ℝ := fun t ↦ y (L₀ - t / k)
  have hz_cd : ContDiff ℝ 2 z := by
    have haff : ContDiff ℝ 2 (fun t : ℝ ↦ L₀ - t / k) :=
      contDiff_const.sub (contDiff_id.div_const k)
    exact hy_cd.comp haff
  have hy_diff : Differentiable ℝ y := hy_cd.differentiable (by norm_num)
  have hdy_diff : Differentiable ℝ (deriv y) := by
    have hcd1 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) y := hy_cd
    exact (contDiff_succ_iff_deriv.mp hcd1).2.2.differentiable one_ne_zero
  have hz_deriv : deriv z = fun t ↦ -(1 / k) * deriv y (L₀ - t / k) := by
    ext t
    have hlin : HasDerivAt (fun u : ℝ ↦ L₀ - u / k) (-(1 / k)) t := by
      simpa using ((hasDerivAt_id t).div_const k).const_sub L₀
    have hcomp : HasDerivAt (fun u : ℝ ↦ y (L₀ - u / k)) (deriv y (L₀ - t / k) * -(1 / k)) t := by
      simpa [Function.comp_def] using (hy_diff (L₀ - t / k)).hasDerivAt.comp t hlin
    change deriv (fun u : ℝ ↦ y (L₀ - u / k)) t = _
    rw [hcomp.deriv, mul_comm]
  have hz_dderiv : ∀ t : ℝ, deriv (deriv z) t = -z t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ L₀ - u / k) (-(1 / k)) t := by
      simpa using ((hasDerivAt_id t).div_const k).const_sub L₀
    have hcomp : HasDerivAt (fun u : ℝ ↦ -(1 / k) * deriv y (L₀ - u / k))
        (-(1 / k) * (deriv (deriv y) (L₀ - t / k) * -(1 / k))) t := by
      simpa [Function.comp_def] using
        ((hdy_diff (L₀ - t / k)).hasDerivAt.comp t hlin).const_mul (-(1 / k))
    rw [hz_deriv, hcomp.deriv]
    have hode := hy_ode (L₀ - t / k)
    have hneg : deriv (deriv y) (L₀ - t / k) = -(k ^ 2 * y (L₀ - t / k)) := by linarith
    rw [hneg]
    change -(1 / k) * (-(k ^ 2 * y (L₀ - t / k)) * -(1 / k)) = -y (L₀ - t / k)
    field_simp [hk]
  have h_one (f : ℝ → ℝ) (u : ℝ) : PaperLib.ODE.realPolyDiffOp 1 f u = f u := by
    rw [PaperLib.ODE.realPolyDiffOp_eq_sum_range (Polynomial.natDegree_one (R := ℝ)).le f u]
    simp
  have hz_poly : ∀ t : ℝ, PaperLib.ODE.realPolyDiffOp (Polynomial.X ^ 2 + 1) z t = 0 := fun t ↦ by
    have h_sq : (Polynomial.X : Polynomial ℝ) ^ 2 = (1 * Polynomial.X) * Polynomial.X := by
      simp [sq]
    rw [PaperLib.ODE.realPolyDiffOp_add_left, h_sq, PaperLib.ODE.realPolyDiffOp_mul_X,
      PaperLib.ODE.realPolyDiffOp_mul_X, h_one, h_one, hz_dderiv t, neg_add_cancel]
  obtain ⟨a, b, hab⟩ :=
    (PaperLib.ODE.contDiff_and_realPolyDiffOp_X_sq_add_one_eq_zero_iff z).mp ⟨hz_cd, hz_poly⟩
  have ha : a = 0 := by
    have h0 := hab 0
    have hz0 : z 0 = 0 := by simp [z, hdir]
    simpa [hz0] using h0.symm
  refine ⟨b, fun x ↦ ?_⟩
  have hsub := hab (k * (L₀ - x))
  have harg : L₀ - k * (L₀ - x) / k = x := by field_simp [hk]; ring
  simp only [z, harg, ha, zero_mul, zero_add] at hsub
  exact hsub

/-- Away from all Dirichlet poles (`∀ j, sin(k L_j) ≠ 0`), `k > 0` is an eigenvalue of the star
graph if and only if it solves the secular equation `secularFunction α L k = 0`. -/
theorem isStarEigenvalue_iff_of_sin_ne_zero {N : ℕ} {α L : Fin N → ℝ} {k : ℝ}
    (hN : 0 < N) (hα : ∀ j, α j ≠ 0) (hL : ∀ j, 0 < L j) (hk : 0 < k)
    (hsin : ∀ j, Real.sin (k * L j) ≠ 0) :
    (∃ ψ, IsStarEigenpair α L k ψ) ↔ secularFunction α L k = 0 := by
  constructor
  · rintro ⟨ψ, hψ⟩
    rw [isStarEigenpair_iff] at hψ
    rcases hψ with ⟨hode, hdir, hbc1, hbc2, ⟨j₀, x₀, _, hx₀⟩⟩
    have hc_exists : ∀ j, ∃ c : ℝ, ∀ x, ψ j x = c * Real.sin (k * (L j - x)) := fun j ↦
      solvesRealHelmholtz1D_dirichlet_eq hk.ne' (hode j) (hdir j)
    choose c hc using hc_exists
    have hc₀ : c j₀ ≠ 0 := fun h0 ↦ hx₀ (by rw [hc j₀ x₀, h0, zero_mul])
    let C : ℝ := α j₀ * c j₀ * Real.sin (k * L j₀)
    have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (hα j₀) hc₀) (hsin j₀)
    have hc_eq : ∀ j, c j = C / (α j * Real.sin (k * L j)) := fun j ↦ by
      have hcont := (satisfiesRealContinuity_iff.mp hbc1) j j₀
      rw [hc j 0, hc j₀ 0, sub_zero] at hcont
      have hαj : α j ≠ 0 := hα j
      have hsj : Real.sin (k * L j) ≠ 0 := hsin j
      have hcont' : α j * (c j * Real.sin (k * L j)) = C := by
        simpa [C, mul_assoc] using hcont
      field_simp [hαj, hsj]
      linarith
    have hψ_eq : ψ = starEigenfun α L k C := by
      ext j x
      rw [hc j x, hc_eq j, starEigenfun_apply]
    rw [hψ_eq] at hbc2
    exact (starEigenfun_bc2_iff hk.ne' hC hα hsin).mp hbc2
  · intro hsec
    refine ⟨starEigenfun α L k 1, ?_⟩
    rw [isStarEigenpair_iff]
    refine ⟨starEigenfun_solvesRealHelmholtz1D α L k 1, starEigenfun_dirichlet α L k 1,
      starEigenfun_bc1 hα hsin, (starEigenfun_bc2_iff hk.ne' one_ne_zero hα hsin).mpr hsec,
      ⟨⟨0, hN⟩, 0, Set.left_mem_Icc.mpr (hL ⟨0, hN⟩).le, ?_⟩⟩
    simp only [starEigenfun_apply, sub_zero]
    have hα0 : α ⟨0, hN⟩ ≠ 0 := hα ⟨0, hN⟩
    have hs0 : Real.sin (k * L ⟨0, hN⟩) ≠ 0 := hsin ⟨0, hN⟩
    field_simp [hα0, hs0]
    exact one_div_ne_zero hα0

/-- A simple Dirichlet pole (`∃! j₀, sin(k L_{j₀}) = 0`) is never an eigenvalue of the star
graph when all vertex weights `α_j` are nonzero. -/
theorem not_isStarEigenvalue_of_unique_sin_eq_zero {N : ℕ} {α L : Fin N → ℝ} {k : ℝ}
    (hα : ∀ j, α j ≠ 0) (hk : 0 < k) (huniq : ∃! j₀ : Fin N, Real.sin (k * L j₀) = 0) :
    ¬ ∃ ψ, IsStarEigenpair α L k ψ := by
  rintro ⟨ψ, hψ⟩
  rw [isStarEigenpair_iff] at hψ
  rcases hψ with ⟨hode, hdir, hbc1, hbc2, ⟨j_nz, x_nz, _, hx_nz⟩⟩
  obtain ⟨j₀, hj₀, huniq_j₀⟩ := huniq
  have hc_exists : ∀ j, ∃ c : ℝ, ∀ x, ψ j x = c * Real.sin (k * (L j - x)) := fun j ↦
    solvesRealHelmholtz1D_dirichlet_eq hk.ne' (hode j) (hdir j)
  choose c hc using hc_exists
  have hψj₀_zero : ψ j₀ 0 = 0 := by rw [hc j₀ 0, sub_zero, hj₀, mul_zero]
  have hc_ne_zero : ∀ j, j ≠ j₀ → c j = 0 := fun j hj ↦ by
    have hsin_ne : Real.sin (k * L j) ≠ 0 := fun hsin0 ↦ hj (huniq_j₀ j hsin0)
    have hcont := (satisfiesRealContinuity_iff.mp hbc1) j j₀
    rw [hψj₀_zero, mul_zero, hc j 0, sub_zero] at hcont
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hcont).resolve_left (hα j))).resolve_right hsin_ne
  have hderiv_ne : ∀ j, j ≠ j₀ → deriv (ψ j) 0 = 0 := fun j hj ↦ by
    have hfun : ψ j = 0 := by ext x; rw [hc j x, hc_ne_zero j hj, zero_mul]; rfl
    rw [hfun]; simp
  rw [satisfiesRealCurrentConservation_iff] at hbc2
  have hsum_single : (∑ j : Fin N, (α j)⁻¹ * deriv (ψ j) 0) = (α j₀)⁻¹ * deriv (ψ j₀) 0 := by
    refine Finset.sum_eq_single j₀ ?_ (fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀)))
    intro j _ hj
    rw [hderiv_ne j hj, mul_zero]
  rw [hsum_single] at hbc2
  have hderiv_j₀ : deriv (ψ j₀) 0 = -c j₀ * k * Real.cos (k * L j₀) := by
    have hfun : ψ j₀ = fun x ↦ c j₀ * Real.sin (k * (L j₀ - x)) := funext (hc j₀)
    rw [hfun, (hasDerivAt_sin_shift (c j₀) k (L j₀) 0).deriv, sub_zero]
  rw [hderiv_j₀] at hbc2
  have hcos_ne : Real.cos (k * L j₀) ≠ 0 := by
    intro hcos0
    have h1 := Real.sin_sq_add_cos_sq (k * L j₀)
    rw [hj₀, hcos0] at h1
    norm_num at h1
  have hcj₀ : c j₀ = 0 := by
    have h1 := (mul_eq_zero.mp hbc2).resolve_left (inv_ne_zero (hα j₀))
    have h2 := (mul_eq_zero.mp h1).resolve_right hcos_ne
    have h3 := (mul_eq_zero.mp h2).resolve_right hk.ne'
    linarith
  have hc_all : ∀ j, c j = 0 := fun j ↦ by
    by_cases hj : j = j₀
    · exact hj ▸ hcj₀
    · exact hc_ne_zero j hj
  exact hx_nz (by rw [hc j_nz x_nz, hc_all j_nz, zero_mul])

/-- Whenever at least two distinct bonds simultaneously satisfy the Dirichlet condition at the
central vertex (`sin(k L_{j₁}) = sin(k L_{j₂}) = 0` for `j₁ ≠ j₂`), `k > 0` is an eigenvalue
via an eigenfunction supported solely on bonds `j₁` and `j₂`. -/
theorem isStarEigenvalue_of_two_sin_eq_zero {N : ℕ} {α L : Fin N → ℝ} {k : ℝ}
    (hα : ∀ j, α j ≠ 0) (hL : ∀ j, 0 < L j) (hk : 0 < k)
    (htwo : ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ Real.sin (k * L j₁) = 0 ∧ Real.sin (k * L j₂) = 0) :
    ∃ ψ, IsStarEigenpair α L k ψ := by
  classical
  obtain ⟨j₁, j₂, hne, hs₁, hs₂⟩ := htwo
  have hc₁ : Real.cos (k * L j₁) ≠ 0 := by
    intro h0; have hsq := Real.sin_sq_add_cos_sq (k * L j₁); rw [hs₁, h0] at hsq; norm_num at hsq
  have hc₂ : Real.cos (k * L j₂) ≠ 0 := by
    intro h0; have hsq := Real.sin_sq_add_cos_sq (k * L j₂); rw [hs₂, h0] at hsq; norm_num at hsq
  let ψ : Fin N → ℝ → ℝ := fun j x ↦
    if j = j₁ then (α j₁ / Real.cos (k * L j₁)) * Real.sin (k * (L j₁ - x))
    else if j = j₂ then -(α j₂ / Real.cos (k * L j₂)) * Real.sin (k * (L j₂ - x))
    else 0
  refine ⟨ψ, ?_⟩
  rw [isStarEigenpair_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj₁ : j = j₁
    · subst hj₁
      have hfun : ψ j = fun x ↦ (α j / Real.cos (k * L j)) * Real.sin (k * (L j - x)) := by
        ext x; simp [ψ]
      rw [hfun]
      exact solvesRealHelmholtz1D_sin_shift (α j / Real.cos (k * L j)) k (L j)
    · by_cases hj₂ : j = j₂
      · subst hj₂
        have hfun : ψ j = fun x ↦ -(α j / Real.cos (k * L j)) * Real.sin (k * (L j - x)) := by
          ext x; simp [ψ, hj₁]
        rw [hfun]
        exact solvesRealHelmholtz1D_sin_shift (-(α j / Real.cos (k * L j))) k (L j)
      · have hfun : ψ j = 0 := by ext x; simp [ψ, hj₁, hj₂]
        rw [hfun, solvesRealHelmholtz1D_iff]
        exact ⟨contDiff_const, fun x ↦ by simp⟩
  · intro j
    by_cases hj₁ : j = j₁
    · subst hj₁; simp [ψ]
    · by_cases hj₂ : j = j₂
      · subst hj₂; simp [ψ, hj₁]
      · simp [ψ, hj₁, hj₂]
  · rw [satisfiesRealContinuity_iff]
    have hψ0 : ∀ j, ψ j 0 = 0 := fun j ↦ by
      by_cases hj₁ : j = j₁
      · subst hj₁; simp [ψ, hs₁]
      · by_cases hj₂ : j = j₂
        · subst hj₂; simp [ψ, hj₁, hs₂]
        · simp [ψ, hj₁, hj₂]
    intro a b
    rw [hψ0 a, hψ0 b, mul_zero, mul_zero]
  · rw [satisfiesRealCurrentConservation_iff]
    have hd1 : deriv (ψ j₁) 0 = -α j₁ * k := by
      have hfun : ψ j₁ = fun x ↦ (α j₁ / Real.cos (k * L j₁)) * Real.sin (k * (L j₁ - x)) := by
        ext x; simp [ψ]
      rw [hfun, (hasDerivAt_sin_shift (α j₁ / Real.cos (k * L j₁)) k (L j₁) 0).deriv, sub_zero]
      field_simp [hc₁]
    have hd2 : deriv (ψ j₂) 0 = α j₂ * k := by
      have hfun : ψ j₂ = fun x ↦ -(α j₂ / Real.cos (k * L j₂)) * Real.sin (k * (L j₂ - x)) := by
        ext x; simp [ψ, hne.symm]
      rw [hfun, (hasDerivAt_sin_shift (-(α j₂ / Real.cos (k * L j₂))) k (L j₂) 0).deriv, sub_zero]
      field_simp [hc₂]
    have hd_other : ∀ j, j ≠ j₁ → j ≠ j₂ → deriv (ψ j) 0 = 0 := fun j hj₁ hj₂ ↦ by
      have hfun : ψ j = 0 := by ext x; simp [ψ, hj₁, hj₂]
      rw [hfun]; simp
    have hsplit : (∑ j : Fin N, (α j)⁻¹ * deriv (ψ j) 0) =
        (α j₁)⁻¹ * deriv (ψ j₁) 0 + (α j₂)⁻¹ * deriv (ψ j₂) 0 := by
      have hsub : ({j₁, j₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
      · intro j _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [hd_other j hmem.1 hmem.2, mul_zero]
    rw [hsplit, hd1, hd2]
    have hα₁ : α j₁ ≠ 0 := hα j₁
    have hα₂ : α j₂ ≠ 0 := hα j₂
    field_simp [hα₁, hα₂]
    ring
  · let δ : ℝ := min (L j₁ / 2) (Real.pi / (2 * k))
    have hδ_pos : 0 < δ := lt_min (half_pos (hL j₁)) (div_pos Real.pi_pos (mul_pos two_pos hk))
    have hδ_le_L : δ ≤ L j₁ / 2 := min_le_left _ _
    have hδ_le_pi : δ ≤ Real.pi / (2 * k) := min_le_right _ _
    let x₀ : ℝ := L j₁ - δ
    have hx₀_mem : x₀ ∈ Set.Icc 0 (L j₁) := ⟨by linarith [hL j₁], by linarith⟩
    have hsin_pos : 0 < Real.sin (k * (L j₁ - x₀)) := by
      have harg : k * (L j₁ - x₀) = k * δ := by simp [x₀]
      rw [harg]
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hδ_pos) ?_
      have hle : k * δ ≤ Real.pi / 2 := by
        calc
          k * δ ≤ k * (Real.pi / (2 * k)) := mul_le_mul_of_nonneg_left hδ_le_pi hk.le
          _ = Real.pi / 2 := by field_simp [hk.ne']
      linarith [Real.pi_pos]
    refine ⟨j₁, x₀, hx₀_mem, ?_⟩
    simp only [ψ, ↓reduceIte]
    exact mul_ne_zero (div_ne_zero (hα j₁) hc₁) hsin_pos.ne'

/-! ### 4. Pole-to-Pole Monotonicity and Root Uniqueness -/

/-- Derivative of `secularFunction α L` away from Dirichlet poles:
`(d/dk) ∑_j (α_j^2 tan(k L_j))⁻¹ = - ∑_j L_j / (α_j^2 sin^2(k L_j))`. -/
theorem hasDerivAt_secularFunction {N : ℕ} (α L : Fin N → ℝ) {k : ℝ}
    (hsin : ∀ j, Real.sin (k * L j) ≠ 0) :
    HasDerivAt (secularFunction α L)
      (-∑ j : Fin N, L j / (α j ^ 2 * Real.sin (k * L j) ^ 2)) k := by
  have hfun : secularFunction α L =
      fun t ↦ ∑ j : Fin N, (α j ^ 2)⁻¹ * (Real.cos (t * L j) / Real.sin (t * L j)) := by
    ext t
    rw [secularFunction_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.tan_eq_sin_div_cos, mul_inv, inv_div]
  rw [hfun]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t ↦ (α j ^ 2)⁻¹ * (Real.cos (t * L j) / Real.sin (t * L j)))
        (-(L j / (α j ^ 2 * Real.sin (k * L j) ^ 2))) k := fun j _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * L j) (L j) k := by
      simpa using (hasDerivAt_id k).mul_const (L j)
    have hcos := hlin.cos
    have hsin' := hlin.sin
    have hquot := (hcos.fun_div hsin' (hsin j)).const_mul (α j ^ 2)⁻¹
    convert hquot using 1
    have hsj : Real.sin (k * L j) ≠ 0 := hsin j
    have h1 := Real.sin_sq_add_cos_sq (k * L j)
    have hnum : -Real.sin (k * L j) * L j * Real.sin (k * L j) -
        Real.cos (k * L j) * (Real.cos (k * L j) * L j) = -L j := by
      calc
        -Real.sin (k * L j) * L j * Real.sin (k * L j) -
            Real.cos (k * L j) * (Real.cos (k * L j) * L j)
          = -L j * (Real.sin (k * L j) ^ 2 + Real.cos (k * L j) ^ 2) := by ring
        _ = -L j := by rw [h1, mul_one]
    rw [hnum]
    field_simp [hsj]
  simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm

/-- Continuity of `secularFunction α L` on any pole-free subset `s`. -/
theorem continuousOn_secularFunction {N : ℕ} {α L : Fin N → ℝ} {s : Set ℝ}
    (hsin : ∀ k ∈ s, ∀ j, Real.sin (k * L j) ≠ 0) :
    ContinuousOn (secularFunction α L) s := fun k hk ↦
  (hasDerivAt_secularFunction α L (hsin k hk)).continuousAt.continuousWithinAt

/-- Strict antitonicity of `secularFunction α L` on any pole-free convex interval `s`. -/
theorem strictAntiOn_secularFunction {N : ℕ} {α L : Fin N → ℝ} {s : Set ℝ}
    (hN : 0 < N) (hα : ∀ j, α j ≠ 0) (hL : ∀ j, 0 < L j) (hs : Convex ℝ s)
    (hsin : ∀ k ∈ s, ∀ j, Real.sin (k * L j) ≠ 0) :
    StrictAntiOn (secularFunction α L) s := by
  refine strictAntiOn_of_deriv_neg hs (continuousOn_secularFunction hsin) fun k hk ↦ ?_
  have hks : k ∈ s := interior_subset hk
  rw [(hasDerivAt_secularFunction α L (hsin k hks)).deriv, neg_lt_zero]
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact div_pos (hL j) (mul_pos (sq_pos_of_ne_zero (hα j)) (sq_pos_of_ne_zero (hsin k hks j)))

/-- General pole-free IVT existence and uniqueness: if `a < b`, `[a, b]` avoids all Dirichlet
poles, `secularFunction α L a > 0`, and `secularFunction α L b < 0`, then there exists a unique
root `k ∈ (a, b)` of `secularFunction α L k = 0`. -/
theorem existsUnique_secular_root_Icc {N : ℕ} {α L : Fin N → ℝ} {a b : ℝ}
    (hN : 0 < N) (hα : ∀ j, α j ≠ 0) (hL : ∀ j, 0 < L j) (hab : a < b)
    (hsin : ∀ k ∈ Set.Icc a b, ∀ j, Real.sin (k * L j) ≠ 0)
    (ha : 0 < secularFunction α L a) (hb : secularFunction α L b < 0) :
    ∃! k, k ∈ Set.Ioo a b ∧ secularFunction α L k = 0 := by
  have hcont : ContinuousOn (secularFunction α L) (Set.Icc a b) :=
    continuousOn_secularFunction hsin
  obtain ⟨k, hk_mem, hk_zero⟩ := intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
  have hanti : StrictAntiOn (secularFunction α L) (Set.Icc a b) :=
    strictAntiOn_secularFunction hN hα hL (convex_Icc a b) hsin
  refine ⟨k, ⟨hk_mem, hk_zero⟩, ?_⟩
  rintro k' ⟨hk'_mem, hk'_zero⟩
  exact hanti.injOn (Set.Ioo_subset_Icc_self hk'_mem) (Set.Ioo_subset_Icc_self hk_mem)
    (hk'_zero.trans hk_zero.symm)

/-- Extended pole-to-pole uniqueness and tight bracket lemma: given `p < a < b < q` with `(p, q)`
pole-free and `0 < secularFunction α L a`, `secularFunction α L b < 0`, there is a unique
secular root in `(a, b)`, which is simultaneously the unique secular root in `(p, q)`. -/
theorem existsUnique_secular_root_Ioo_bracket {N : ℕ} {α L : Fin N → ℝ} {p q a b : ℝ}
    (hN : 0 < N) (hα : ∀ j, α j ≠ 0) (hL : ∀ j, 0 < L j)
    (hpa : p < a) (hab : a < b) (hbq : b < q)
    (hsin : ∀ k ∈ Set.Ioo p q, ∀ j, Real.sin (k * L j) ≠ 0)
    (ha : 0 < secularFunction α L a) (hb : secularFunction α L b < 0) :
    (∃! k, k ∈ Set.Ioo a b ∧ secularFunction α L k = 0) ∧
      (∃! k, k ∈ Set.Ioo p q ∧ secularFunction α L k = 0) := by
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo p q := Set.Icc_subset_Ioo hpa hbq
  have huniq_Ioo := existsUnique_secular_root_Icc hN hα hL hab
    (fun k hk j ↦ hsin k (hIcc_sub hk) j) ha hb
  have hanti : StrictAntiOn (secularFunction α L) (Set.Ioo p q) :=
    strictAntiOn_secularFunction hN hα hL (convex_Ioo p q) hsin
  obtain ⟨k₀, ⟨hk₀_ab, hk₀_zero⟩, hk₀_uniq⟩ := huniq_Ioo
  refine ⟨⟨k₀, ⟨hk₀_ab, hk₀_zero⟩, hk₀_uniq⟩,
    ⟨k₀, ⟨Set.Ioo_subset_Ioo hpa.le hbq.le hk₀_ab, hk₀_zero⟩, ?_⟩⟩
  rintro k' ⟨hk'_pq, hk'_zero⟩
  exact hanti.injOn hk'_pq (Set.Ioo_subset_Ioo hpa.le hbq.le hk₀_ab)
    (hk'_zero.trans hk₀_zero.symm)


end Papers.arxiv_2312_01448
