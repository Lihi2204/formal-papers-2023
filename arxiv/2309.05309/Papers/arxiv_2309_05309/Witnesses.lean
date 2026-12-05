module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Panos Parpas, "Simba: A
   Scalable Bilevel Preconditioned Gradient Method for Fast Evasion of Flat Areas and Saddle
   Points", arXiv:2309.05309v1, https://arxiv.org/abs/2309.05309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05309.Defs
public import Papers.arxiv_2309_05309.Objectives
public import Papers.arxiv_2309_05309.Convergence
public import Papers.arxiv_2309_05309.Randomized

import Mathlib.Analysis.Matrix.PosDef

/-!
# Intended-Domain Witnesses and Statement-Discrepancy Counterexamples

This module establishes under standard Lean axioms concrete non-degenerate intended-domain
instantiations (`n = 3`, `n_l = 2`, `r = 1`, anisotropic diagonal quadratic and multi-component
empirical risk objectives, decoupled layerwise parameters, EMA momentum states, matrix-valued
outer-product preconditioners, and non-convex sigmoid nonlinear least squares) jointly satisfying
all hypotheses of the deterministic, randomized, fine-step, and adaptive Simba convergence
theorems, together with compiling counterexamples for the statement discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2309_05309.quad3Obj`,
  `Papers.arxiv_2309_05309.isStronglyConvexSmooth_quad3Obj`,
  `Papers.arxiv_2309_05309.subspaceEmb01`, `Papers.arxiv_2309_05309.R01`,
  `Papers.arxiv_2309_05309.P01`: concrete `n = 3, n_l = 2, r = 1` anisotropic strongly convex
  smooth objective (`μ = 1, L = 4`) and coordinate-projection transfer pair.
* `Papers.arxiv_2309_05309.witness_coarse_steps_linear_convergence`,
  `Papers.arxiv_2309_05309.witness_fine_steps_linear_convergence`,
  `Papers.arxiv_2309_05309.witness_uniform_random_expected_convergence`,
  `Papers.arxiv_2309_05309.witness_adaptive_steps_convergence`: non-degenerate (`x0 ≠ x*`)
  joint instantiations of Theorem 3.4, Theorem 3.5, randomized uniform coordinate-sampling
  convergence in expectation, and adaptive coarse/fine switching on `quad3Obj`.
* `Papers.arxiv_2309_05309.matrixOuterProd_mul_left`,
  `Papers.arxiv_2309_05309.witness_matrixPrecond_posDef`,
  `Papers.arxiv_2309_05309.witness_momentumIter_nonempty`,
  `Papers.arxiv_2309_05309.witness_empiricalRisk_decoupled_and_sigmoidNLLS`: instantiations of
  matrix outer-product preconditioners, EMA momentum iterates, empirical risk sums, decoupled
  layerwise parameter equivalences, and non-convex sigmoid NLLS objectives.
* `Papers.arxiv_2309_05309.not_unsquared_grad_diff_bound_diagQuadObj`,
  `Papers.arxiv_2309_05309.assumption_coarse_unsatisfiable_global`,
  `Papers.arxiv_2309_05309.assumption_coarse_unsatisfiable_along_iter`,
  `Papers.arxiv_2309_05309.not_coarseContractionFactor_le_fineContractionFactor`,
  `Papers.arxiv_2309_05309.not_fine_convergence_using_coarseDir`,
  `Papers.arxiv_2309_05309.unparenthesized_iteration_bound_ne`,
  `Papers.arxiv_2309_05309.iteration_bound_needs_ceil`: compiling counterexamples and
  unsatisfiability proofs for all compiled-source discrepancies.

## Source correspondence

From `template.tex` (`arXiv:2309.05309v1`):

* Section 2.2(c) (line 247): `matrixOuterProd_mul_left`, `witness_matrixPrecond_posDef`.
* Section 3, Assumption `\label{ass: coarse}` & Theorem `\label{theorem: coarse steps}`
  (lines 302–326, 340, 387): `assumption_coarse_unsatisfiable_global`,
  `assumption_coarse_unsatisfiable_along_iter`, `not_unsquared_grad_diff_bound_diagQuadObj`,
  `unparenthesized_iteration_bound_ne`, `iteration_bound_needs_ceil`.
* Section 3, Theorem `\label{theorem: fine steps}` (lines 420–440):
  `not_coarseContractionFactor_le_fineContractionFactor`, `not_fine_convergence_using_coarseDir`.
* Intended-domain joint witnesses: `witness_coarse_steps_linear_convergence`,
  `witness_fine_steps_linear_convergence`, `witness_uniform_random_expected_convergence`,
  `witness_adaptive_steps_convergence`, `witness_momentumIter_nonempty`,
  `witness_empiricalRisk_decoupled_and_sigmoidNLLS`.

## Formalization Notes

Collects compiling counterexamples and impossibility theorems for the unsquared gradient-difference
display (line 340), the unsatisfiability of the positive threshold `e > 0` in Assumption
`\label{ass: coarse}` (lines 302–308), the reversed contraction-rate chain `0 < c_hat ≤ c < 1`
(line 438), the `\hat{d}_k` typo in Theorem `\label{theorem: fine steps}` (line 425), and the
unparenthesized logarithmic iteration bounds (lines 323, 387, 432).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_05309

noncomputable section

/-! ### Non-degenerate intended-domain witness (`n = 3`, `n_l = 2`, `r = 1`) -/

section IntendedDomainWitness

/-- Anisotropic diagonal weights `(1, 2, 4)` on `ℝ^3` (`μ = 1 < L = 4`). -/
def quad3Weights : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 4

/-- Definitional formula for `quad3Weights`. -/
theorem quad3Weights_def :
    quad3Weights = fun i : Fin 3 ↦ if i = 0 then 1 else if i = 1 then 2 else 4 :=
  rfl

/-- All entries of `quad3Weights` lie in `[1, 4]`. -/
theorem quad3Weights_bounds (i : Fin 3) : 1 ≤ quad3Weights i ∧ quad3Weights i ≤ 4 := by
  fin_cases i <;> norm_num [quad3Weights_def]

/-- Concrete anisotropic strongly convex smooth objective on `ℝ^3` with minimum value `5` at `0`.
-/
def quad3Obj : EuclideanSpace ℝ (Fin 3) → ℝ :=
  diagQuadObj quad3Weights 5

/-- Definitional formula for `quad3Obj`. -/
theorem quad3Obj_def : quad3Obj = diagQuadObj quad3Weights 5 := rfl

/-- `quad3Obj` satisfies `IsStronglyConvexSmooth 1 4`. -/
theorem isStronglyConvexSmooth_quad3Obj : IsStronglyConvexSmooth 1 4 quad3Obj := by
  rw [quad3Obj_def]
  exact isStronglyConvexSmooth_diagQuadObj (by norm_num) (by norm_num) quad3Weights_bounds

/-- Unique minimizer of `quad3Obj` is `0`. -/
theorem minimizer_quad3Obj : minimizer isStronglyConvexSmooth_quad3Obj = 0 :=
  minimizer_diagQuadObj (by norm_num) (by norm_num) quad3Weights_bounds

/-- Minimum value of `quad3Obj` equals `5`. -/
theorem quad3Obj_minimizer : quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) = 5 := by
  rw [minimizer_quad3Obj, quad3Obj_def, diagQuadObj_zero]

/-- Coordinate embedding selecting the first two coordinates `{0, 1}` of `Fin 3`. -/
def subspaceEmb01 : Fin 2 ↪ Fin 3 :=
  ⟨fun i ↦ Fin.castLE (by omega) i, fun i j hij ↦ by ext; simpa using congr_arg Fin.val hij⟩

/-- Definitional formula for `subspaceEmb01`. -/
theorem subspaceEmb01_def :
    subspaceEmb01 =
      ⟨fun i : Fin 2 ↦ Fin.castLE (by omega) i,
        fun i j hij ↦ by ext; simpa using congr_arg Fin.val hij⟩ :=
  rfl

/-- Two-dimensional coordinate restriction `R01 : Matrix (Fin 2) (Fin 3) ℝ`. -/
def R01 : Matrix (Fin 2) (Fin 3) ℝ :=
  coordRestriction subspaceEmb01

/-- Prolongation `P01 = R01ᵀ : Matrix (Fin 3) (Fin 2) ℝ`. -/
def P01 : Matrix (Fin 3) (Fin 2) ℝ :=
  coordProlongation subspaceEmb01

/-- `(R01, P01)` satisfies `IsTransferPair`. -/
theorem isTransferPair_R01_P01 : IsTransferPair R01 P01 :=
  isTransferPair_coordRestriction subspaceEmb01

/-- Joint operator norm bound `opNormBound R01 P01 = 1`. -/
theorem opNormBound_R01_P01 : opNormBound R01 P01 = 1 :=
  opNormBound_coordRestriction (by norm_num) subspaceEmb01

/-- Subspace initialization `x0Sub = (2, 2, 0)` in `ℝ^3`. -/
def x0Sub : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then 2 else if i = 1 then 2 else 0

/-- Full-space initialization `x0Full = (2, 2, 1)` in `ℝ^3`. -/
def x0Full : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then 2 else if i = 1 then 2 else 1

/-- `x0Sub` is distinct from the minimizer `0`. -/
theorem x0Sub_ne_minimizer : x0Sub ≠ minimizer isStronglyConvexSmooth_quad3Obj := by
  rw [minimizer_quad3Obj]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
  norm_num [x0Sub] at h0

/-- `x0Full` is distinct from the minimizer `0`. -/
theorem x0Full_ne_minimizer : x0Full ≠ minimizer isStronglyConvexSmooth_quad3Obj := by
  rw [minimizer_quad3Obj]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
  norm_num [x0Full] at h0

/-- Exact initial suboptimality `quad3Obj x0Sub - quad3Obj (minimizer ...) = 6`. -/
theorem quad3Obj_x0Sub_sub :
    quad3Obj x0Sub - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) = 6 := by
  rw [quad3Obj_minimizer, quad3Obj_def, diagQuadObj_apply]
  norm_num [Fin.sum_univ_three, quad3Weights_def, x0Sub]

/-- Exact initial suboptimality `quad3Obj x0Full - quad3Obj (minimizer ...) = 8`. -/
theorem quad3Obj_x0Full_sub :
    quad3Obj x0Full - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) = 8 := by
  rw [quad3Obj_minimizer, quad3Obj_def, diagQuadObj_apply]
  norm_num [Fin.sum_univ_three, quad3Weights_def, x0Full]

private theorem subspaceEmb01_zero : subspaceEmb01 0 = 0 := rfl

private theorem subspaceEmb01_one : subspaceEmb01 1 = 1 := rfl

private theorem euclidCLM_P01_coord2 (y : EuclideanSpace ℝ (Fin 2)) :
    (euclidCLM P01 y).ofLp 2 = 0 := by
  simp [P01, coordProlongation_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    subspaceEmb01_zero, subspaceEmb01_one]

private theorem simbaCoarseConstIter_x0Sub_coord2 (k : ℕ) :
    (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub k).ofLp
      2 = 0 := by
  induction k with
  | zero => simp [x0Sub]
  | succ k ih =>
    simp only [simbaCoarseIter_succ, simbaCoarseStep_def, simbaCoarseDir_def, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, euclidCLM_P01_coord2, neg_zero, mul_zero,
      add_zero, ih]

private theorem norm_R01_eq_of_coord2_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v.ofLp 2 = 0) :
    ‖euclidCLM R01 v‖ = ‖v‖ := by
  have hsq : ‖euclidCLM R01 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [R01, norm_euclidCLM_coordRestriction_sq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, subspaceEmb01_def, Real.norm_eq_abs, sq_abs,
      hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rfl
  nlinarith [norm_nonneg (euclidCLM R01 v), norm_nonneg v]

/-- Joint witness for Theorem 3.4 on the non-degenerate (`n = 3, n_l = 2, r = 1`) anisotropic
quadratic `quad3Obj` starting at `x0Sub = (2, 2, 0) ≠ minimizer`: establishes `IsTransferPair`,
`ξ ∈ (0, min 1 ‖R01‖)`, global coarse capture `hCoarse`, linear convergence, convergence to
`quad3Obj 0 = 5`, and `ε`-accuracy in `Nat.ceil (coarseIterationBound ...)` steps. -/
theorem witness_coarse_steps_linear_convergence {ε : ℝ} (hε : 0 < ε) :
    let x := simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
    let c_hat := coarseContractionFactor (1 / 2) (1 / 2) 1 (opNormBound R01 P01) 64 4
    let K := Nat.ceil (coarseIterationBound (quad3Obj x0Sub)
      (quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj)) ε c_hat)
    IsTransferPair R01 P01 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 (min 1 (l2OpNorm R01)) ∧
      (∀ k : ℕ, gradient quad3Obj (x k) ≠ 0 →
        (1 / 2 : ℝ) * ‖gradient quad3Obj (x k)‖ < ‖euclidCLM R01 (gradient quad3Obj (x k))‖) ∧
      (∀ k : ℕ, quad3Obj (x (k + 1)) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤
        c_hat * (quad3Obj (x k) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) ∧
      Filter.Tendsto (fun k ↦ quad3Obj (x k)) Filter.atTop
        (nhds (quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) ∧
      quad3Obj (x K) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤ ε := by
  dsimp only
  have hR_norm : l2OpNorm R01 = 1 := l2OpNorm_coordRestriction (by norm_num) subspaceEmb01
  have hξ : (1 / 2 : ℝ) ∈ Set.Ioo 0 (min 1 (l2OpNorm R01)) := by
    rw [hR_norm, min_self]; exact ⟨by norm_num, by norm_num⟩
  have hM_init : 2 * 4 * (opNormBound R01 P01) ^ 2 *
      (quad3Obj x0Sub - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj)) ≤ 64 := by
    rw [opNormBound_R01_P01, quad3Obj_x0Sub_sub]; norm_num
  have hCoarse : ∀ k : ℕ,
      gradient quad3Obj
          (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
            k) ≠ 0 →
        (1 / 2 : ℝ) * ‖gradient quad3Obj
          (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
            k)‖ <
          ‖euclidCLM R01 (gradient quad3Obj
            (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
              k))‖ := fun k hk ↦ by
    have hgrad2 : (gradient quad3Obj
        (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
          k)).ofLp 2 = 0 := by
      rw [show (gradient quad3Obj
          (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
            k)).ofLp 2 =
          quad3Weights 2 *
            (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
              k).ofLp 2 by rw [quad3Obj_def, ofLp_gradient_diagQuadObj],
        simbaCoarseConstIter_x0Sub_coord2 k, mul_zero]
    rw [norm_R01_eq_of_coord2_zero hgrad2]
    have hpos : 0 < ‖gradient quad3Obj
        (simbaCoarseConstIter quad3Obj R01 P01 (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64 x0Sub
          k)‖ :=
      norm_pos_iff.mpr hk
    linarith
  have hω_pos : 0 < opNormBound R01 P01 := by rw [opNormBound_R01_P01]; norm_num
  have hξω : (1 / 2 : ℝ) < opNormBound R01 P01 := by rw [opNormBound_R01_P01]; norm_num
  refine ⟨isTransferPair_R01_P01, hξ, hCoarse,
    coarse_steps_explicit_rate_seq isStronglyConvexSmooth_quad3Obj (le_rfl : 1 + 1 ≤ 2)
      (fun _ ↦ isTransferPair_R01_P01) hω_pos (fun _ ↦ le_rfl) hξ.1 hξω (by norm_num)
      (by norm_num) x0Sub hM_init hCoarse,
    coarse_steps_tendsto isStronglyConvexSmooth_quad3Obj (le_rfl : 1 + 1 ≤ 2)
      (fun _ ↦ isTransferPair_R01_P01) hω_pos (fun _ ↦ le_rfl) hξ.1 hξω (by norm_num)
      (by norm_num) x0Sub hM_init hCoarse,
    coarse_steps_ceil_accuracy isStronglyConvexSmooth_quad3Obj (le_rfl : 1 + 1 ≤ 2)
      (fun _ ↦ isTransferPair_R01_P01) hω_pos (fun _ ↦ le_rfl) hξ.1 hξω (by norm_num)
      (by norm_num) x0Sub_ne_minimizer hM_init hCoarse hε⟩

/-- Joint witness for Theorem 3.5 on `quad3Obj` (`n = 3, r = 1`, `x0Full = (2, 2, 1) ≠ minimizer`):
proves linear contraction at rate `c = fineContractionFactor (1/2) 1 64 4 < 1`, convergence to
`quad3Obj 0 = 5`, and `ε`-accuracy in `Nat.ceil (fineIterationBound ...)` steps. -/
theorem witness_fine_steps_linear_convergence {ε : ℝ} (hε : 0 < ε) :
    let x := simbaFineIter quad3Obj (by omega : 1 + 1 ≤ 3) (1 / 2) 4 64 x0Full
    let c := fineContractionFactor (1 / 2) 1 64 4
    let K := Nat.ceil (fineIterationBound (quad3Obj x0Full)
      (quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj)) ε c)
    (∀ k : ℕ, quad3Obj (x (k + 1)) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤
        c * (quad3Obj (x k) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) ∧
      Filter.Tendsto (fun k ↦ quad3Obj (x k)) Filter.atTop
        (nhds (quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) ∧
      quad3Obj (x K) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤ ε := by
  dsimp only
  have hM_init : 2 * 4 * (quad3Obj x0Full - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj)) ≤
      64 := by
    rw [quad3Obj_x0Full_sub]; norm_num
  refine ⟨fun k ↦ (fine_steps_explicit_rate isStronglyConvexSmooth_quad3Obj (by omega : 1 + 1 ≤ 3)
      (by norm_num) (by norm_num) x0Full hM_init k).1,
    fine_steps_tendsto isStronglyConvexSmooth_quad3Obj (by omega : 1 + 1 ≤ 3)
      (by norm_num) (by norm_num) x0Full hM_init,
    fine_steps_ceil_accuracy isStronglyConvexSmooth_quad3Obj (by omega : 1 + 1 ≤ 3)
      (by norm_num) (by norm_num) x0Full_ne_minimizer hM_init hε⟩

/-- Unconditional randomized expectation witness on `quad3Obj` (`n = 3, n_l = 2, r = 1`) with i.i.d.
uniform without-replacement coordinate draws `CoordDraw 3 2` (cardinality `3`) and `x0Full`:
verifies `IsProbabilityMeasure (simbaRandomMeasure 3 2)`, expected geometric contraction, and
convergence of expected objective values to `quad3Obj 0 = 5`. -/
theorem witness_uniform_random_expected_convergence :
    Fintype.card (CoordDraw 3 2) = 3 ∧
      IsProbabilityMeasure (simbaRandomMeasure 3 2) ∧
      (∀ k : ℕ,
        (∫ ω, quad3Obj (simbaUniformRandomIter quad3Obj (le_rfl : 1 + 1 ≤ 2) (1 / 2) (1 / 2) 4 64
          x0Full k ω) ∂simbaRandomMeasure 3 2) -
            quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤
          (coarseContractionFactor (1 / 2) (1 / 2) 1 1 64 4) ^ k * 8) ∧
      Filter.Tendsto
        (fun k ↦ ∫ ω, quad3Obj (simbaUniformRandomIter quad3Obj (le_rfl : 1 + 1 ≤ 2)
          (1 / 2) (1 / 2) 4 64 x0Full k ω) ∂simbaRandomMeasure 3 2)
        Filter.atTop (nhds (quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) := by
  have hξ_bound : (1 / 2 : ℝ) ≤ Real.sqrt ((2 : ℝ) / (3 : ℝ)) := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) / (3 : ℝ) := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt hsq
  have hM_init : 2 * 4 * (quad3Obj x0Full - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj)) ≤
      64 := by
    rw [quad3Obj_x0Full_sub]; norm_num
  refine ⟨by rw [card_coordDraw]; decide, isProbabilityMeasure_simbaRandomMeasure (by decide),
    fun k ↦ ?_,
    simbaUniformRandomIter_expected_tendsto isStronglyConvexSmooth_quad3Obj (le_rfl : 1 + 1 ≤ 2)
      (by decide : 2 < 3) (m := 1 / 2) (M := 64) (by norm_num) hξ_bound (by norm_num)
      (by norm_num) x0Full hM_init⟩
  have hle := simbaUniformRandomIter_expected_suboptimality_le isStronglyConvexSmooth_quad3Obj
    (le_rfl : 1 + 1 ≤ 2) (by decide : 2 ≤ 3) (m := 1 / 2) (M := 64) (by norm_num) hξ_bound
    (by norm_num) (by norm_num) x0Full hM_init k
  rwa [quad3Obj_x0Full_sub] at hle

/-- Joint adaptive coarse/fine switching witness on `quad3Obj` (`n = 3, n_l = 2, r_c = r_f = 1`)
with fixed transfer pair `(R01, P01)`, threshold `e = 1/4`, and `x0Full = (2, 2, 1)`: exhibits
both global linear convergence and eventual switch to fine steps. -/
theorem witness_adaptive_steps_convergence :
    let Rseq : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ ↦ R01
    let Pseq : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ P01
    let x := simbaAdaptiveIter quad3Obj Rseq Pseq (le_rfl : 1 + 1 ≤ 2) (by omega : 1 + 1 ≤ 3)
      (1 / 2) (1 / 4) (1 / 2) 4 64 1 x0Full
    (∀ k : ℕ, quad3Obj (x (k + 1)) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤
        coarseContractionFactor (1 / 2) (1 / 2) 1 1 64 4 *
          (quad3Obj (x k) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) ∧
      (∃ K : ℕ, ∀ k ≥ K,
        ¬ IsEffectiveCoarseDir (Rseq k) (1 / 2) (1 / 4) (gradient quad3Obj (x k)) ∧
          x (k + 1) = simbaFineStep quad3Obj (by omega : 1 + 1 ≤ 3) (1 / 2) 4 64 (x k) ∧
          quad3Obj (x (k + 1)) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤
            fineContractionFactor (1 / 2) 1 64 4 *
              (quad3Obj (x k) - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) := by
  dsimp only
  let Rseq : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ ↦ R01
  let Pseq : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ P01
  have hM_init : 2 * 4 * max 1 ((1 : ℝ) ^ 2) *
      (quad3Obj x0Full - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj)) ≤ 64 := by
    rw [quad3Obj_x0Full_sub]; norm_num
  have hRP : ∀ k : ℕ, opNormBound (Rseq k) (Pseq k) ≤ 1 := fun _ ↦ by
    rw [opNormBound_R01_P01]
  refine ⟨fun k ↦ (adaptive_steps_linear_convergence isStronglyConvexSmooth_quad3Obj
      (le_rfl : 1 + 1 ≤ 2) (by omega : 1 + 1 ≤ 3) (e := 1 / 4) (fun _ ↦ isTransferPair_R01_P01)
      zero_lt_one hRP (by norm_num) (by norm_num) (by norm_num) (by norm_num) x0Full hM_init
      k).1, ?_⟩
  set c_hat := coarseContractionFactor (1 / 2) (1 / 2) 1 1 64 4
  have hc_mem := coarseContractionFactor_mem_Ioo (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 64)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have htend : Filter.Tendsto (fun k : ℕ ↦ c_hat ^ k * 8) Filter.atTop (nhds 0) := by
    convert (tendsto_pow_atTop_nhds_zero_of_lt_one hc_mem.1.le hc_mem.2).mul_const (8 : ℝ)
    ring
  have hev : ∀ᶠ k in Filter.atTop, c_hat ^ k * 8 < (1 / 4 : ℝ) ^ 2 / (2 * 4 * 1 ^ 2) :=
    htend.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨K, fun k hk ↦ adaptive_steps_eventually_fine isStronglyConvexSmooth_quad3Obj
    (le_rfl : 1 + 1 ≤ 2) (by omega : 1 + 1 ≤ 3) (fun _ ↦ isTransferPair_R01_P01) zero_lt_one
    hRP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x0Full hM_init k ?_⟩
  rw [quad3Obj_x0Full_sub]
  exact (hK k hk).le

/-- Matrix outer-product restriction equivariance for Section 2.2(c):
`(R * G) * (R * G)ᵀ = R * (G * Gᵀ) * Rᵀ`. -/
theorem matrixOuterProd_mul_left {n n_l d : ℕ} (R : Matrix (Fin n_l) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin d) ℝ) :
    matrixOuterProd (R * G) = R * matrixOuterProd G * Rᵀ := by
  simp only [matrixOuterProd_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Concrete instantiation of the Section 2.2(c) matrix-parameter outer-product preconditioner on
a `3 × 2` gradient matrix restricted by `R01`, yielding a positive definite inverse square root. -/
theorem witness_matrixPrecond_posDef :
    let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.1 + j.1 + 1 : ℝ)
    let Ql := matrixOuterProd (R01 * G)
    Ql = R01 * matrixOuterProd G * R01ᵀ ∧
      (regInvSqrtPrecond (isHermitian_matrixOuterProd (R01 * G)) (le_rfl : 1 + 1 ≤ 2)
        (1 / 2)).PosDef := by
  dsimp only
  refine ⟨matrixOuterProd_mul_left R01 _, posDef_regInvSqrtPrecond _ (le_rfl : 1 + 1 ≤ 2)
    (by norm_num)⟩

/-- Concrete non-trivial instantiation of `SimbaMomentumState`, `simbaMomentumStep`, and
`simbaMomentumIter` (Algorithm 1 with `β = 9 / 10`, `t_k = 1 / 100`, `R01, P01`) on `quad3Obj`,
showing the first EMA iterate `x₁ ≠ x0Full` moves away from initialization. -/
theorem witness_momentumIter_nonempty :
    let iter := simbaMomentumIter (gradient quad3Obj) (fun _ ↦ R01) (fun _ ↦ P01)
      (le_rfl : 1 + 1 ≤ 2) (1 / 2) (9 / 10) (fun _ ↦ 1 / 100) x0Full
    (iter 1).gradEMA = gradient quad3Obj x0Full ∧ (iter 1).x ≠ x0Full := by
  dsimp only
  refine ⟨by simp [simbaMomentumIter_succ, simbaMomentumStep_gradEMA], fun heq ↦ ?_⟩
  rw [simbaMomentumIter_succ, simbaMomentumStep_x, simbaMomentumIter_zero] at heq
  simp only [smul_zero, zero_add, simbaCoarseDir_eq_smul] at heq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
  have hgrad_x0 : gradient quad3Obj x0Full = WithLp.toLp 2 fun i ↦ quad3Weights i * x0Full.ofLp i :=
    by rw [quad3Obj_def, gradient_diagQuadObj]
  have hRx0 : (euclidCLM R01 (gradient quad3Obj x0Full)).ofLp 0 = 2 := by
    rw [hgrad_x0]
    simp [R01, subspaceEmb01_zero, quad3Weights_def, x0Full]
  have hPR0 : (euclidCLM P01 (euclidCLM R01 (gradient quad3Obj x0Full))).ofLp 0 = 2 := by
    simp only [Fin.isValue, ofLp_euclidCLM_apply, P01, coordProlongation_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, subspaceEmb01_zero, subspaceEmb01_one,
      ↓reduceIte, zero_ne_one, one_mul, zero_mul, add_zero]
    simp only [Fin.isValue, ofLp_euclidCLM_apply, Matrix.mulVec, dotProduct] at hRx0
    exact hRx0
  have hc_pos : 0 < (Real.sqrt (max (‖euclidCLM R01 (gradient quad3Obj x0Full)‖ ^ 2)
      (1 / 2 : ℝ)))⁻¹ := by positivity
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hPR0] at h0
  nlinarith

/-- Joint instantiation of `empiricalRisk` (`m = 2` strongly convex components summing to
`quad3Obj`), `decoupledParamEquiv` (`2` layers of dimensions `1` and `2`), and non-convex
`sigmoidNLLS` (`m = 2, n = 3`). -/
theorem witness_empiricalRisk_decoupled_and_sigmoidNLLS :
    let comp : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i ↦
      if i = 0 then diagQuadObj (fun j ↦ if j = 0 then 1 else if j = 1 then 1 else 2) 5
      else diagQuadObj (fun j ↦ if j = 0 then 1 else if j = 1 then 3 else 6) 5
    empiricalRisk comp = quad3Obj ∧
      IsStronglyConvexSmooth 1 6 (empiricalRisk comp) ∧
      (∀ x : PiLp 2 (fun l : Fin 2 ↦ EuclideanSpace ℝ (Fin (![1, 2] l))),
        ‖decoupledParamEquiv ![1, 2] x‖ = ‖x‖) ∧
      (∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 3)) (b : Fin 2 → ℝ),
        ¬ ConvexOn ℝ univ (sigmoidNLLS a b)) := by
  refine ⟨?_, ?_, fun x ↦ norm_decoupledParamEquiv ![1, 2] x,
    exists_not_convexOn_sigmoidNLLS_of_pos (by decide : 0 < 2) (by decide : 0 < 3)⟩
  · ext x
    simp only [empiricalRisk_apply, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
      one_ne_zero, diagQuadObj_apply, Fin.sum_univ_three, quad3Obj_def, quad3Weights_def]
    norm_num [Fin.ext_iff]
    ring
  · refine isStronglyConvexSmooth_empiricalRisk (by decide : 0 < 2) fun i ↦ ?_
    fin_cases i
    · exact isStronglyConvexSmooth_diagQuadObj (by norm_num) (by norm_num) fun j ↦ by
        fin_cases j <;> norm_num
    · exact isStronglyConvexSmooth_diagQuadObj (by norm_num) (by norm_num) fun j ↦ by
        fin_cases j <;> norm_num

end IntendedDomainWitness

/-! ### Compiling counterexamples and structural impossibility proofs for
`README.md#formalization-notes` -/

section ErrataCounterexamples

/-- Counterexample for the unnumbered gradient-difference display (Section 3 proof, line 340) on
`diagQuadObj (fun _ : Fin 1 ↦ 2) 0` (`μ = 1`, `L = 3`): omitting the exponent `2` on
`‖gradient f x - gradient f y‖` fails at `x = 0`, `y = (4)`. -/
theorem not_unsquared_grad_diff_bound_diagQuadObj :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := diagQuadObj (fun _ ↦ (2 : ℝ)) 0
    IsStronglyConvexSmooth 1 3 f ∧
      ¬ ∀ x y : EuclideanSpace ℝ (Fin 1),
        f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
          1 / (2 * (1 : ℝ)) * ‖gradient f x - gradient f y‖ := by
  dsimp only
  refine ⟨isStronglyConvexSmooth_diagQuadObj (by norm_num) (by norm_num)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩), fun h ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (4 : ℝ)
  have hy := h 0 y
  have hgrad0 : gradient (diagQuadObj (fun _ : Fin 1 ↦ (2 : ℝ)) 0) 0 = 0 := by
    ext i; simp
  have hgrady : ‖gradient (diagQuadObj (fun _ : Fin 1 ↦ (2 : ℝ)) 0) y‖ = 8 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ)]
    norm_num [ofLp_gradient_diagQuadObj, y]
  have hfy : diagQuadObj (fun _ : Fin 1 ↦ (2 : ℝ)) 0 y = 16 := by
    norm_num [diagQuadObj_apply, y]
  rw [diagQuadObj_zero, hgrad0, inner_zero_left, zero_sub, norm_neg, hgrady, hfy] at hy
  norm_num at hy

/-- Global unsatisfiability of the positive threshold `e > 0` in Assumption `\label{ass: coarse}`:
in every positive dimension `n ≥ 1`, for every `IsStronglyConvexSmooth` function `f`, every
matrix `R : Matrix (Fin n_l) (Fin n) ℝ`, and every `e > 0`, there exists `x ∈ ℝ^n` with
`gradient f x ≠ 0` and `‖euclidCLM R (gradient f x)‖ ≤ e`. -/
theorem assumption_coarse_unsatisfiable_global {n n_l : ℕ} (hn : 0 < n) {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (R : Matrix (Fin n_l) (Fin n) ℝ) {e : ℝ} (he : 0 < e) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      gradient f x ≠ 0 ∧ ‖euclidCLM R (gradient f x)‖ ≤ e := by
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by simp [v]
  let δ : ℝ := e / (2 * L * (l2OpNorm R + 1))
  have hL : 0 < L := hf.lipschitz_pos
  have hR : 0 ≤ l2OpNorm R := l2OpNorm_nonneg R
  have hδ : 0 < δ := by positivity
  let x : EuclideanSpace ℝ (Fin n) := minimizer hf + δ • v
  have hx_dist : ‖x - minimizer hf‖ = δ := by
    rw [show x - minimizer hf = δ • v by simp [x], norm_smul, Real.norm_of_nonneg hδ.le, hv_norm,
      mul_one]
  have hgrad_ne : gradient f x ≠ 0 := by
    have hlow := hf.mu_mul_norm_sub_minimizer_le_norm_grad x
    rw [hx_dist] at hlow
    have hpos : 0 < ‖gradient f x‖ := (mul_pos hf.mu_pos hδ).trans_le hlow
    exact norm_pos_iff.mp hpos
  have hgrad_le : ‖gradient f x‖ ≤ L * δ := by
    have h := hf.grad_lipschitz (minimizer hf) x
    rwa [gradient_minimizer hf, sub_zero, hx_dist] at h
  have hR_le : ‖euclidCLM R (gradient f x)‖ ≤ e := by
    calc ‖euclidCLM R (gradient f x)‖
        ≤ l2OpNorm R * ‖gradient f x‖ := norm_euclidCLM_le R (gradient f x)
      _ ≤ l2OpNorm R * (L * δ) := mul_le_mul_of_nonneg_left hgrad_le hR
      _ ≤ (l2OpNorm R + 1) * (L * δ) := by gcongr; linarith
      _ = e / 2 := by
          dsimp only [δ]
          have hden : l2OpNorm R + 1 ≠ 0 := by linarith
          field_simp [hL.ne', hden]
      _ ≤ e := by linarith
  exact ⟨x, hgrad_ne, hR_le⟩

/-- Trajectory-level unsatisfiability of the positive threshold `e > 0` in Assumption
`\label{ass: coarse}`: for any `IsStronglyConvexSmooth` function `f`, any transfer sequence
`(R k, P k)`, and any non-minimizer initialization `x0 ≠ minimizer hf`, `simbaCoarseIter` never
reaches `minimizer hf` in finite steps (`gradient f (x k) ≠ 0` for all `k`), yet under coarse
directional capture `‖euclidCLM (R k) (gradient f (x k))‖ → 0`, so every `e > 0` fails at some
iterate `k`. -/
theorem assumption_coarse_unsatisfiable_along_iter {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω : ℝ}
    (hTrans : ∀ k : ℕ, IsTransferPair (R k) (P k))
    (hω_pos : 0 < ω) (hRP : ∀ k : ℕ, opNormBound (R k) (P k) ≤ ω)
    (hξ : 0 < ξ) (hξω : ξ < ω) (hm : 0 < m) (hmM : m ≤ M)
    {x0 : EuclideanSpace ℝ (Fin n)} (hx0 : x0 ≠ minimizer hf)
    (hM_init : 2 * L * ω ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ k : ℕ,
      gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k) ≠ 0 →
        ξ * ‖gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k)‖ <
          ‖euclidCLM (R k) (gradient f (simbaCoarseIter f R P hr ξ m L M ω x0 k))‖) :
    let x := simbaCoarseIter f R P hr ξ m L M ω x0
    (∀ k : ℕ, gradient f (x k) ≠ 0) ∧
      (∀ e > 0, ∃ k : ℕ, ‖euclidCLM (R k) (gradient f (x k))‖ ≤ e) := by
  dsimp only
  set x := simbaCoarseIter f R P hr ξ m L M ω x0
  have hL : 0 < L := hf.lipschitz_pos
  have hM : 0 < M := hm.trans_le hmM
  have hne : ∀ k : ℕ, x k ≠ minimizer hf := by
    intro k
    induction k with
    | zero => simpa [x] using hx0
    | succ k ih =>
      have hdist_pos : 0 < ‖x k - minimizer hf‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ih)
      have hgrad_le : ‖gradient f (x k)‖ ≤ L * ‖x k - minimizer hf‖ := by
        have h := hf.grad_lipschitz (minimizer hf) (x k)
        rwa [gradient_minimizer hf, sub_zero] at h
      have hdir_le : ‖simbaCoarseDir (R k) (P k) (gradient f (x k)) hr m‖ ≤
          (ω ^ 2 / Real.sqrt m) * (L * ‖x k - minimizer hf‖) :=
        (norm_simbaCoarseDir_le f (R k) (P k) hr hm hω_pos.le (hRP k) (x k)).trans
          (mul_le_mul_of_nonneg_left hgrad_le (by positivity))
      have ht_nn : 0 ≤ coarseStepSize ξ m L M ω :=
        (coarseStepSize_pos hξ hm hL hM hω_pos).le
      have hstep_le : ‖x (k + 1) - x k‖ ≤
          (ξ ^ 2 / ω ^ 2) * (Real.sqrt m / Real.sqrt M) * ‖x k - minimizer hf‖ := by
        have hdiff : x (k + 1) - x k =
            coarseStepSize ξ m L M ω • simbaCoarseDir (R k) (P k) (gradient f (x k)) hr m := by
          simp [x, simbaCoarseIter_succ, simbaCoarseStep_def]
        rw [hdiff, norm_smul, Real.norm_of_nonneg ht_nn]
        have hmul := mul_le_mul_of_nonneg_left hdir_le ht_nn
        refine hmul.trans_eq ?_
        rw [coarseStepSize_def]
        have hsqm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
        have hsqm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
        have hsqM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
        field_simp [hL.ne', hω_pos.ne', hsqm_ne, hsqM_ne]
        rw [Real.sq_sqrt hm.le]
      have hratio_lt : (ξ ^ 2 / ω ^ 2) * (Real.sqrt m / Real.sqrt M) < 1 := by
        have h1 : ξ ^ 2 / ω ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hω_pos)).mpr (by nlinarith)
        have h2 : Real.sqrt m / Real.sqrt M ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr hM)).mpr (Real.sqrt_le_sqrt hmM)
        have h1_nn : 0 ≤ ξ ^ 2 / ω ^ 2 := by positivity
        nlinarith
      have hstep_lt : ‖x (k + 1) - x k‖ < ‖x k - minimizer hf‖ :=
        hstep_le.trans_lt (mul_lt_of_lt_one_left hdist_pos hratio_lt)
      intro heq
      rw [heq, norm_sub_rev] at hstep_lt
      exact lt_irrefl _ hstep_lt
  refine ⟨fun k ↦ mt (eq_minimizer_iff_gradient_eq_zero hf).mpr (hne k), fun e he ↦ ?_⟩
  have htend := coarse_steps_tendsto hf hr hTrans hω_pos hRP hξ hξω hm hmM x0 hM_init hCoarse
  have hsub_tend : Filter.Tendsto (fun k ↦ 2 * L * ω ^ 2 * (f (x k) - f (minimizer hf)))
      Filter.atTop (nhds 0) := by
    have h0 := (htend.sub_const (f (minimizer hf))).const_mul (2 * L * ω ^ 2)
    simpa [sub_self, mul_zero] using h0
  have hev : ∀ᶠ k in Filter.atTop, 2 * L * ω ^ 2 * (f (x k) - f (minimizer hf)) < e ^ 2 :=
    hsub_tend.eventually (gt_mem_nhds (sq_pos_of_pos he))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k, hk⟩ := hev
  refine ⟨k, ?_⟩
  have hbound := coarse_steps_inductive_bounds_seq hf hr hTrans hω_pos hRP hξ hξω hm hmM x0
    hM_init hCoarse k
  have hfxk : f (x k) ≤ f x0 :=
    geometric_sublevel_le hf (coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM
      hξ hξω) hbound.1
  have hRk_le : ‖euclidCLM (R k) (gradient f (x k))‖ ^ 2 ≤
      2 * L * ω ^ 2 * (f (x k) - f (minimizer hf)) := by
    have hR : l2OpNorm (R k) ≤ ω := (l2OpNorm_left_le_opNormBound (R k) (P k)).trans (hRP k)
    have hn : ‖euclidCLM (R k) (gradient f (x k))‖ ≤ ω * ‖gradient f (x k)‖ :=
      (norm_euclidCLM_le (R k) _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow] at hsq
    calc ‖euclidCLM (R k) (gradient f (x k))‖ ^ 2
        ≤ ω ^ 2 * ‖gradient f (x k)‖ ^ 2 := hsq
      _ ≤ ω ^ 2 * (2 * L * (f (x k) - f (minimizer hf))) :=
          mul_le_mul_of_nonneg_left (hf.norm_grad_sq_le_two_mul_lipschitz_sub_minimizer _)
            (sq_nonneg ω)
      _ = 2 * L * ω ^ 2 * (f (x k) - f (minimizer hf)) := by ring
  have hsq_lt : ‖euclidCLM (R k) (gradient f (x k))‖ ^ 2 ≤ e ^ 2 := hRk_le.trans (hk k le_rfl).le
  nlinarith [norm_nonneg (euclidCLM (R k) (gradient f (x k)))]

/-- Counterexample disproving the reversed rate chain `0 < c_hat ≤ c < 1` in the proof of Theorem
3.5 (line 438): with `μ = 1, L = 4, m = 1/2, M = 64, ξ = 1/2, ω = 1`, we have `c < c_hat`. -/
theorem not_coarseContractionFactor_le_fineContractionFactor :
    fineContractionFactor (1 / 2) 1 64 4 < coarseContractionFactor (1 / 2) (1 / 2) 1 1 64 4 ∧
      ¬ (coarseContractionFactor (1 / 2) (1 / 2) 1 1 64 4 ≤ fineContractionFactor (1 / 2) 1 64 4) :=
  by
  have hlt := (fineContractionFactor_lt_coarseContractionFactor (ξ := 1 / 2) (m := 1 / 2)
    (μ := 1) (ω := 1) (M := 64) (L := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1
  exact ⟨hlt, not_le_of_gt hlt⟩

/-- Counterexample showing that replacing `d_k` by the coarse direction `\hat{d}_k` in Theorem 3.5
(line 425) fails: on `quad3Obj` (`n = 3, n_l = 1, r = 0`) with `R` projecting onto coordinate `0`
and `x0 = (0, 0, 1) ≠ minimizer`, a single step along `\hat{d}_0` stays at `x0` and fails every
contraction `c ∈ (0, 1)`. -/
theorem not_fine_convergence_using_coarseDir :
    let s0 : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
    let R := coordRestriction s0
    let P := coordProlongation s0
    let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 2 then 1 else 0
    let x1 := x0 + ((1 / 2 : ℝ) / (4 * Real.sqrt 64)) •
      simbaCoarseDir R P (gradient quad3Obj x0) (le_rfl : 0 + 1 ≤ 1) (1 / 2)
    x0 ≠ minimizer isStronglyConvexSmooth_quad3Obj ∧
      IsTransferPair R P ∧
      x1 = x0 ∧
      ∀ c ∈ Set.Ioo (0 : ℝ) 1,
        ¬ (quad3Obj x1 - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) ≤
          c * (quad3Obj x0 - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj))) := by
  dsimp only
  let s0 : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  let R := coordRestriction s0
  let P := coordProlongation s0
  let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 2 then 1 else 0
  have hx0_ne : x0 ≠ minimizer isStronglyConvexSmooth_quad3Obj := by
    rw [minimizer_quad3Obj]
    intro h
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h
    norm_num [x0] at h2
  have hR_grad : euclidCLM R (gradient quad3Obj x0) = 0 := by
    ext i
    rw [quad3Obj_def, gradient_diagQuadObj]
    simp only [ofLp_euclidCLM_apply, R, s0, x0, coordRestriction_apply,
      Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.zero_apply]
    split_ifs with h
    · cases h
    · rfl
  have hx1_eq : x0 + ((1 / 2 : ℝ) / (4 * Real.sqrt 64)) •
      simbaCoarseDir R P (gradient quad3Obj x0) (le_rfl : 0 + 1 ≤ 1) (1 / 2) = x0 := by
    rw [simbaCoarseDir_def, hR_grad, map_zero, map_zero, neg_zero, smul_zero, add_zero]
  refine ⟨hx0_ne, isTransferPair_coordRestriction s0, hx1_eq, fun c hc hle ↦ ?_⟩
  rw [hx1_eq] at hle
  have hsub_pos : 0 < quad3Obj x0 - quad3Obj (minimizer isStronglyConvexSmooth_quad3Obj) :=
    (suboptimality_pos_iff isStronglyConvexSmooth_quad3Obj).mpr hx0_ne
  nlinarith [hc.2]

/-- Counterexample showing that omitting parentheses in `log ((f0 - fStar) / ε) / log (1 / c_hat)`
(lines 323, 387, 432) yields a different expression: at `f0 = 6, fStar = 5, ε = 1/2, c_hat = 1/2`,
`f0 - fStar / ε = -4` while `(f0 - fStar) / ε = 2`. -/
theorem unparenthesized_iteration_bound_ne :
    let f0 : ℝ := 6
    let fStar : ℝ := 5
    let ε : ℝ := 1 / 2
    let c_hat : ℝ := 1 / 2
    f0 - fStar / ε = -4 ∧
      (f0 - fStar) / ε = 2 ∧
      Real.log (f0 - fStar / ε) / Real.log (1 / c_hat) ≠
        coarseIterationBound f0 fStar ε c_hat := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun heq ↦ ?_⟩
  rw [coarseIterationBound_def] at heq
  have h1 : (6 : ℝ) - 5 / (1 / 2) = -4 := by norm_num
  have h2 : ((6 : ℝ) - 5) / (1 / 2) = 2 := by norm_num
  have hlog_pos : Real.log ((1 : ℝ) / (1 / 2)) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 1 / (1 / 2))).ne'
  have hlogs : Real.log (-4) = Real.log 2 := by
    have hmul := congr_arg (· * Real.log ((1 : ℝ) / (1 / 2))) heq
    simp only [div_mul_cancel₀ _ hlog_pos] at hmul
    rwa [h1, h2] at hmul
  rw [Real.log_neg_eq_log] at hlogs
  exact (Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 4)).ne hlogs.symm

/-- Counterexample showing that the real-valued bound `coarseIterationBound` must be rounded up
(`Nat.ceil`) rather than truncated (`Nat.floor`) to guarantee `ε`-accuracy. -/
theorem iteration_bound_needs_ceil :
    let f0 : ℝ := 8
    let fStar : ℝ := 5
    let ε : ℝ := 1
    let c_hat : ℝ := 1 / 2
    let kFloor := Nat.floor (coarseIterationBound f0 fStar ε c_hat)
    let kCeil := Nat.ceil (coarseIterationBound f0 fStar ε c_hat)
    kFloor = 1 ∧
      kCeil = 2 ∧
      ε < c_hat ^ kFloor * (f0 - fStar) ∧
      c_hat ^ kCeil * (f0 - fStar) ≤ ε := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : coarseIterationBound 8 5 1 (1 / 2) = Real.log 3 / Real.log 2 := by
    rw [coarseIterationBound_def]; norm_num
  have hgt1 : 1 < coarseIterationBound 8 5 1 (1 / 2) := by
    rw [hbound, one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlt2 : coarseIterationBound 8 5 1 (1 / 2) < 2 := by
    rw [hbound, div_lt_iff₀ hlog2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hfloor : Nat.floor (coarseIterationBound 8 5 1 (1 / 2)) = 1 := by
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
    exact ⟨hgt1.le, hlt2⟩
  have hceil : Nat.ceil (coarseIterationBound 8 5 1 (1 / 2)) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    exact ⟨hgt1, hlt2.le⟩
  refine ⟨hfloor, hceil, ?_, ?_⟩
  · rw [hfloor]; norm_num
  · rw [hceil]; norm_num

end ErrataCounterexamples

end

end Papers.arxiv_2309_05309
