module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Goldwurm, Marco Vignati,
   "Large deviation properties for pattern statistics in primitive rational models",
   arXiv:2306.07877, https://arxiv.org/abs/2306.07877, DOI:
   https://doi.org/10.1016/j.tcs.2024.115055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07877.PrimitiveLDP

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Large Deviations on the Full Interval `(0, 1)` and Rate Function Shape

This module formalizes Section 6 (`\label{sec:interval01}`, Theorem 3 / `\label{teo:ladin01}`
and the analytic and boundary properties of `I(x)` on `(0, 1)`) of Massimiliano Goldwurm and
Marco Vignati, *Large deviation properties for pattern statistics in primitive rational models*
(`arXiv:2306.07877`):

1. **Perron roots `λ_A` and `λ_B` and boundary limits**:
   - `perronEigA = R.matA.perronRoot` and `perronEigB = R.matB.perronRoot` satisfy
     `0 ≤ λ_A < λ` and `0 ≤ λ_B < λ`, with `λ_A > 0` (resp. `λ_B > 0`) equivalent to `A`
     (resp. `B`) having a nonzero complex eigenvalue.
   - `lim_{t → -∞} y(t) = λ_B` (`tendsto_perronEig_atBot`) and
     `lim_{t → +∞} y(t) e^{-t} = λ_A` (`tendsto_perronEig_mul_exp_neg_atTop`).
   - By convexity of `t ↦ log y(t)`, when `λ_B > 0` we obtain `U = lim_{t → -∞} β(t) = 0` and
     `lim_{t → -∞} t * β(t) = 0`; symmetrically when `λ_A > 0` we obtain
     `V = lim_{t → +∞} β(t) = 1` and `lim_{t → +∞} t * (β(t) - 1) = 0`.
2. **Theorem 3 (`\label{teo:ladin01}`, `primitive_hasLargeDeviationProperty_Ioo_zero_one`)**:
   when `A + B` is primitive and both `A` and `B` have a nonzero eigenvalue (`λ_A > 0` and
   `λ_B > 0`), `Y_n = |w|_a` satisfies a large deviation property on `(0, 1)` with rate
   function `I(x) = -log (y(τ_x) / (λ * exp (x * τ_x)))`.
3. **Analyticity, strict convexity, derivatives, and boundary limits of `I(x)`**:
   - `τ_x` is real-analytic on `(0, 1)` (`analyticAt_tiltParam`),
   - `I'(x) = τ_x` (`hasDerivAt_primitiveRate`), so `I` is strictly decreasing on `(0, β)`,
     strictly increasing on `(β, 1)`, and attains its unique minimum `I(β) = 0`,
   - `lim_{x → 0⁺} I'(x) = -∞` and `lim_{x → 1⁻} I'(x) = +∞`,
   - `I''(x) = τ'_x > 0` (`hasDerivAt_deriv_primitiveRate`) and `I` is strictly convex on `(0, 1)`
     (`strictConvexOn_primitiveRate`),
   - `lim_{x → 0⁺} I(x) = log (λ / λ_B)` and `lim_{x → 1⁻} I(x) = log (λ / λ_A)`.
4. **Intended-domain witness & defective-`B` counterexample**:
   `finTwoMarkovRep_hasLargeDeviationProperty_Ioo_zero_one` verifies Theorem 3 on a concrete
   `2 × 2` primitive Markov model, while `not_exists_biorthogonal_eigenvectors_finTwoDefectiveBRep`
   shows that when `B = [[1, 1], [0, 1]]` has a defective Perron root `λ_B = 1`, no left/right
   eigenvectors satisfy `v_B' u_B = 1` (Section 6, lines 686–687), though Theorem 3 itself
   continues to hold via our convexity proof.

## Main declarations

* `RationalLinearRep.perronEigA`, `RationalLinearRep.perronEigB`,
  `RationalLinearRep.perronEigA_pos_iff_exists_eigenvalue_ne_zero`,
  `RationalLinearRep.perronEigB_pos_iff_exists_eigenvalue_ne_zero`,
  `RationalLinearRep.perronEigA_lt_perronEig`, `RationalLinearRep.perronEigB_lt_perronEig`
* `RationalLinearRep.tendsto_perronEig_atBot`,
  `RationalLinearRep.tendsto_perronEig_mul_exp_neg_atTop`,
  `RationalLinearRep.logPerronSlopeInf_eq_zero_of_perronEigB_pos`,
  `RationalLinearRep.logPerronSlopeSup_eq_one_of_perronEigA_pos`,
  `RationalLinearRep.primitive_hasLargeDeviationProperty_Ioo_zero_one`
* `RationalLinearRep.analyticAt_tiltParam`, `RationalLinearRep.hasDerivAt_tiltParam`,
  `RationalLinearRep.hasDerivAt_primitiveRate`, `RationalLinearRep.strictAntiOn_primitiveRate`,
  `RationalLinearRep.strictMonoOn_primitiveRate`,
  `RationalLinearRep.tendsto_deriv_primitiveRate_zero_right`,
  `RationalLinearRep.tendsto_deriv_primitiveRate_one_left`,
  `RationalLinearRep.hasDerivAt_deriv_primitiveRate`,
  `RationalLinearRep.strictConvexOn_primitiveRate`,
  `RationalLinearRep.tendsto_primitiveRate_zero_right`,
  `RationalLinearRep.tendsto_primitiveRate_one_left`
* `finTwoMarkovRep_hasLargeDeviationProperty_Ioo_zero_one`,
  `finTwoDefectiveBRep`, `not_exists_biorthogonal_eigenvectors_finTwoDefectiveBRep`

## Source correspondence

Corresponds to Section 6 (lines 668–882) of `main.tex`:
* Perron roots `λ_A, λ_B < λ` and equivalence with nonzero eigenvalue (lines 674–685):
  `perronEigA`, `perronEigB`, `perronEigA_lt_perronEig`, `perronEigB_lt_perronEig`,
  `perronEigA_pos_iff_exists_eigenvalue_ne_zero`,
  `perronEigB_pos_iff_exists_eigenvalue_ne_zero`.
* Limits `U = 0` and `V = 1` (`\label{limiteapi}`, lines 685–716):
  `logPerronSlopeInf_eq_zero_of_perronEigB_pos`,
  `logPerronSlopeSup_eq_one_of_perronEigA_pos`.
* Theorem 3 (`\label{teo:ladin01}`, lines 719–727):
  `primitive_hasLargeDeviationProperty_Ioo_zero_one`.
* Analyticity, derivatives `I'(x) = τ_x`, `I''(x) = τ'_x > 0`, strict convexity, and boundary
  limits `log(λ/λ_B)`, `log(λ/λ_A)` (lines 729–770): `analyticAt_tiltParam`,
  `hasDerivAt_primitiveRate`, `strictAntiOn_primitiveRate`, `strictMonoOn_primitiveRate`,
  `tendsto_deriv_primitiveRate_zero_right`, `tendsto_deriv_primitiveRate_one_left`,
  `hasDerivAt_deriv_primitiveRate`, `strictConvexOn_primitiveRate`,
  `tendsto_primitiveRate_zero_right`, `tendsto_primitiveRate_one_left`.

## Formalization Notes

In Section 6 (lines 685–696 of `arXiv:2306.07877`), the prose proof of `U = 0` assumes that
when `λ_B > 0`, `B` admits left and right eigenvectors `v_B, u_B` normalized by `v_B' u_B = 1`
with `u_t v_t' → u_B v_B'`, deducing `y'(t) = O(e^t)`. When `λ_B` is a defective eigenvalue
(e.g. `B = [[1, 1], [0, 1]]`, `A = [[1, 0], [1, 0]]`, formalized in `finTwoDefectiveBRep`), no
such eigenvectors satisfy `v_B' u_B = 1`
(`not_exists_biorthogonal_eigenvectors_finTwoDefectiveBRep`), and `y'(t) = Θ(e^{t/2})`. Using
convexity of `t ↦ log y(t)` instead, Theorem 3 (`primitive_hasLargeDeviationProperty_Ioo_zero_one`)
and the boundary limits `U = 0`, `V = 1`, and `I(0⁺) = log(λ/λ_B)` still hold unconditionally.
-/

@[expose] public section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2306_07877

namespace RationalLinearRep

variable {m : ℕ} (R : RationalLinearRep m)

/-! ### 1. Perron Roots `λ_A` and `λ_B` and `A ↔ B` Duality -/

section SubmatrixPerronRoots

/-- The spectral radius / Perron root `λ_A` of `A` (Section 6, line 677). -/
noncomputable def perronEigA : ℝ := R.matA.perronRoot

/-- The spectral radius / Perron root `λ_B` of `B` (Section 6, line 677). -/
noncomputable def perronEigB : ℝ := R.matB.perronRoot

theorem perronEigA_def : R.perronEigA = R.matA.perronRoot := rfl

theorem perronEigB_def : R.perronEigB = R.matB.perronRoot := rfl

theorem perronEigA_nonneg : 0 ≤ R.perronEigA := Matrix.perronRoot_nonneg R.matA

theorem perronEigB_nonneg : 0 ≤ R.perronEigB := Matrix.perronRoot_nonneg R.matB

private lemma perronRoot_pos_iff_exists_eigenvalue_ne_zero {M : Matrix (Fin m) (Fin m) ℝ}
    [Nonempty (Fin m)] (hM : ∀ i j, 0 ≤ M i j) :
    0 < M.perronRoot ↔ ∃ α ∈ spectrum ℂ (M.map (↑) : Matrix (Fin m) (Fin m) ℂ), α ≠ 0 := by
  constructor
  · intro hpos
    obtain ⟨r, hr0, hspec, v, _, hv0, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM
    have hr_eq : r = M.perronRoot := by
      rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hspec
      have h1 := congrArg ENNReal.toReal hspec
      simpa [ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg M)] using
        h1.symm
    refine ⟨(r : ℂ), ?_, Complex.ofReal_ne_zero.mpr (hr_eq ▸ hpos.ne')⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Complex.ofReal ∘ v, fun h0 ↦ hv0 (funext fun i ↦ Complex.ofReal_injective
      (congrFun h0 i)), ?_⟩
    ext i
    have hi := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  · rintro ⟨α, hα, hα0⟩
    have hle : ENNReal.ofReal ‖α‖ ≤ spectralRadius ℂ (M.map (↑) : Matrix (Fin m) (Fin m) ℂ) := by
      rw [spectralRadius, quasispectrum_eq_spectrum_union_zero]
      exact le_iSup_of_le α (le_iSup_of_le (Or.inl hα) (by simp))
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
    have hnorm_le : ‖α‖ ≤ M.perronRoot := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      simpa [ENNReal.toReal_ofReal (norm_nonneg α),
        ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg M)] using h1
    exact lt_of_lt_of_le (norm_pos_iff.mpr hα0) hnorm_le

/-- `λ_A > 0` if and only if `A` has a nonzero complex eigenvalue (Section 6, line 685). -/
theorem perronEigA_pos_iff_exists_eigenvalue_ne_zero (hR : R.IsAdmissible) :
    0 < R.perronEigA ↔
      ∃ α ∈ spectrum ℂ (R.matA.map (↑) : Matrix (Fin m) (Fin m) ℂ), α ≠ 0 := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  exact perronRoot_pos_iff_exists_eigenvalue_ne_zero R.matA_nonneg

/-- `λ_B > 0` if and only if `B` has a nonzero complex eigenvalue (Section 6, line 685). -/
theorem perronEigB_pos_iff_exists_eigenvalue_ne_zero (hR : R.IsAdmissible) :
    0 < R.perronEigB ↔
      ∃ α ∈ spectrum ℂ (R.matB.map (↑) : Matrix (Fin m) (Fin m) ℂ), α ≠ 0 := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  exact perronRoot_pos_iff_exists_eigenvalue_ne_zero R.matB_nonneg

/-- `λ_A < λ` when `A + B` is primitive and `B ≠ 0` (Section 6, line 682). -/
theorem perronEigA_lt_perronEig (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.perronEigA < R.perronEig 0 := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  rw [perronEigA_def, perronEig_def, realWeightedMatrix_zero]
  refine perronRoot_lt_of_le_ne hprim R.matA_nonneg (fun i j ↦ ?_) (fun h ↦ hR.matB_ne_zero ?_)
  · rw [totalMatrix_def, Matrix.add_apply]; linarith [R.matB_nonneg i j]
  · ext i j
    have hij := congrFun (congrFun h i) j
    rw [totalMatrix_def, Matrix.add_apply] at hij
    simp only [Matrix.zero_apply]; linarith

/-- `λ_B < λ` when `A + B` is primitive and `A ≠ 0` (Section 6, line 682). -/
theorem perronEigB_lt_perronEig (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.perronEigB < R.perronEig 0 := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  rw [perronEigB_def, perronEig_def, realWeightedMatrix_zero]
  refine perronRoot_lt_of_le_ne hprim R.matB_nonneg (fun i j ↦ ?_) (fun h ↦ hR.matA_ne_zero ?_)
  · rw [totalMatrix_def, Matrix.add_apply]; linarith [R.matA_nonneg i j]
  · ext i j
    have hij := congrFun (congrFun h i) j
    rw [totalMatrix_def, Matrix.add_apply] at hij
    simp only [Matrix.zero_apply]; linarith

/-- Swapping `A` and `B` exchanges `a` and `b` counts (`Y_n ↔ n - Y_n`) and `t ↔ -t`. -/
def swapAB : RationalLinearRep m where
  init := R.init
  matA := R.matB
  matB := R.matA
  final := R.final
  init_nonneg := R.init_nonneg
  matA_nonneg := R.matB_nonneg
  matB_nonneg := R.matA_nonneg
  final_nonneg := R.final_nonneg

@[simp]
theorem swapAB_totalMatrix : R.swapAB.totalMatrix = R.totalMatrix :=
  add_comm R.matB R.matA

theorem swapAB_isAdmissible (hR : R.IsAdmissible) : R.swapAB.IsAdmissible where
  matA_ne_zero := hR.matB_ne_zero
  matB_ne_zero := hR.matA_ne_zero
  exists_pos_word := fun n hn ↦ by
    rw [R.swapAB.exists_pos_seriesWeight_iff_totalWeight_pos n, totalWeight_def, swapAB_totalMatrix]
    exact (R.exists_pos_seriesWeight_iff_totalWeight_pos n).mp (hR.exists_pos_word n hn)

theorem swapAB_isPrimitive (hprim : R.totalMatrix.IsPrimitive) :
    R.swapAB.totalMatrix.IsPrimitive := by
  rwa [swapAB_totalMatrix]

@[simp]
theorem swapAB_perronEigA : R.swapAB.perronEigA = R.perronEigB := rfl

@[simp]
theorem swapAB_perronEigB : R.swapAB.perronEigB = R.perronEigA := rfl

theorem swapAB_realWeightedMatrix_neg (t : ℝ) :
    R.swapAB.realWeightedMatrix (-t) = Real.exp (-t) • R.realWeightedMatrix t := by
  ext i j
  simp only [swapAB, realWeightedMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, add_comm]

theorem swapAB_perronEig_neg (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    R.swapAB.perronEig (-t) = Real.exp (-t) * R.perronEig t := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  obtain ⟨u, _, hu, _, _, hMu, _⟩ := R.exists_perronEigenvectors hR hprim t
  have hprim_swap := R.swapAB.isPrimitive_realWeightedMatrix (R.swapAB_isPrimitive hprim) (-t)
  rw [perronEig_def]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hprim_swap.isIrreducible
    (mul_nonneg (Real.exp_pos _).le (R.perronEig_pos hR hprim t).le) hu
    (by rw [swapAB_realWeightedMatrix_neg, Matrix.smul_mulVec, hMu, smul_smul])

theorem swapAB_logPerronSlope_neg (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) :
    R.swapAB.logPerronSlope (-t) = 1 - R.logPerronSlope t := by
  have hR' := R.swapAB_isAdmissible hR
  have hprim' := R.swapAB_isPrimitive hprim
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ R.swapAB.perronEig (-s))
      (-deriv R.swapAB.perronEig (-t)) t := by
    have h1 := ((R.swapAB.analyticAt_perronEig hR' hprim' (-t)).differentiableAt.hasDerivAt).comp t
      (hasDerivAt_neg t)
    simpa [Function.comp_def] using h1
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * R.perronEig s)
      ((-Real.exp (-t)) * R.perronEig t + Real.exp (-t) * deriv R.perronEig t) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact hexp.mul (R.analyticAt_perronEig hR hprim t).differentiableAt.hasDerivAt
  have heq : (fun s : ℝ ↦ R.swapAB.perronEig (-s)) =
      (fun s : ℝ ↦ Real.exp (-s) * R.perronEig s) :=
    funext (R.swapAB_perronEig_neg hR hprim)
  rw [heq] at hd_lhs
  have hderiv_eq := hd_lhs.unique hd_rhs
  have hy_pos : 0 < R.perronEig t := R.perronEig_pos hR hprim t
  have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
  rw [logPerronSlope_def, logPerronSlope_def, R.swapAB_perronEig_neg hR hprim t]
  field_simp [hy_pos.ne', hexp_ne]
  linarith

theorem swapAB_logPerronSlopeInf (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.swapAB.logPerronSlopeInf = 1 - R.logPerronSlopeSup := by
  have hR' := R.swapAB_isAdmissible hR
  have hprim' := R.swapAB_isPrimitive hprim
  have hlim1 : Tendsto (fun t : ℝ ↦ R.swapAB.logPerronSlope (-t)) atTop
      (𝓝 R.swapAB.logPerronSlopeInf) :=
    (R.swapAB.tendsto_logPerronSlope_atBot hR' hprim').comp tendsto_neg_atTop_atBot
  have hlim2 : Tendsto (fun t : ℝ ↦ 1 - R.logPerronSlope t) atTop (𝓝 (1 - R.logPerronSlopeSup)) :=
    tendsto_const_nhds.sub (R.tendsto_logPerronSlope_atTop hR hprim)
  have heq : (fun t : ℝ ↦ R.swapAB.logPerronSlope (-t)) =
      (fun t : ℝ ↦ 1 - R.logPerronSlope t) :=
    funext (R.swapAB_logPerronSlope_neg hR hprim)
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

theorem swapAB_tiltParam_one_sub (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    R.swapAB.tiltParam (1 - x) = -R.tiltParam x := by
  refine R.swapAB.tiltParam_eq_of_logPerronSlope_eq (R.swapAB_isAdmissible hR)
    (R.swapAB_isPrimitive hprim) ?_
  rw [R.swapAB_logPerronSlope_neg hR hprim, R.logPerronSlope_tiltParam hR hprim hx]

theorem swapAB_primitiveRate_one_sub (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    R.swapAB.primitiveRate (1 - x) = R.primitiveRate x := by
  have hR' := R.swapAB_isAdmissible hR
  have hprim' := R.swapAB_isPrimitive hprim
  rw [primitiveRate_def, primitiveRate_def, R.swapAB_tiltParam_one_sub hR hprim hx,
    R.swapAB_perronEig_neg hR hprim, show (0 : ℝ) = -(0 : ℝ) by ring,
    R.swapAB_perronEig_neg hR hprim 0, neg_zero, Real.exp_zero, one_mul]
  have hy_pos : 0 < R.perronEig (R.tiltParam x) := R.perronEig_pos hR hprim _
  have hlam_pos : 0 < R.perronEig 0 := R.perronEig_pos hR hprim 0
  have hexp1 : Real.exp (-R.tiltParam x) * R.perronEig (R.tiltParam x) /
      (R.perronEig 0 * Real.exp ((1 - x) * -R.tiltParam x)) =
      R.perronEig (R.tiltParam x) / (R.perronEig 0 * Real.exp (x * R.tiltParam x)) := by
    have hsplit : Real.exp ((1 - x) * -R.tiltParam x) =
        Real.exp (-R.tiltParam x) * Real.exp (x * R.tiltParam x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have he1 : Real.exp (-R.tiltParam x) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp (x * R.tiltParam x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hlam_pos.ne', he1, he2]
  rw [hexp1]

end SubmatrixPerronRoots

/-! ### 2. Boundary Limits `U = 0`, `V = 1`, and Theorem 3 -/

section BoundaryLimitsAndTheoremThree

private lemma tendsto_fin_sum {α : Type*} {l : Filter α} {f : Fin m → α → ℝ} {g : Fin m → ℝ}
    (hf : ∀ i, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i : Fin m, f i x) l (𝓝 (∑ i : Fin m, g i)) := by
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma tendsto_realWeightedMatrix_pow_atBot (k : ℕ) (i j : Fin m) :
    Tendsto (fun t : ℝ ↦ ((R.realWeightedMatrix t) ^ k) i j) atBot (𝓝 ((R.matB ^ k) i j)) := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    have hstep : (fun t : ℝ ↦ ((R.realWeightedMatrix t) ^ (k + 1)) i j) =
        fun t : ℝ ↦ ∑ l : Fin m, ((R.realWeightedMatrix t) ^ k) i l *
          (Real.exp t * R.matA l j + R.matB l j) := by
      ext t
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [realWeightedMatrix_def]
    rw [hstep, pow_succ, Matrix.mul_apply]
    refine tendsto_fin_sum fun l ↦ (ih i l).mul ?_
    simpa [zero_mul, zero_add] using
      ((Real.tendsto_exp_atBot.mul_const (R.matA l j)).add tendsto_const_nhds)

/-- `lim_{t → -∞} y(t) = λ_B` (Section 6, line 690). -/
theorem tendsto_perronEig_atBot (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    Tendsto R.perronEig atBot (𝓝 R.perronEigB) := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards with t
    have hprim_t := R.isPrimitive_realWeightedMatrix hprim t
    obtain ⟨rB, hrB0, hspecB, vB, _, hvB0, hBvB⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg R.matB_nonneg
    have hrB_eq : rB = R.perronEigB := by
      rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hspecB
      rw [perronEigB_def]
      have h1 := congrArg ENNReal.toReal hspecB
      simpa [ENNReal.toReal_ofReal hrB0, ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg R.matB)]
        using h1.symm
    have hmem : (R.perronEigB : ℂ) ∈ spectrum ℂ
        ((R.matB.map (↑) : Matrix (Fin m) (Fin m) ℂ)) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      refine ⟨Complex.ofReal ∘ vB, fun h0 ↦ hvB0 (funext fun i ↦ Complex.ofReal_injective
        (congrFun h0 i)), ?_⟩
      ext i
      have hi := congrFun hBvB i
      rw [hrB_eq] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      exact_mod_cast hi
    have hle := norm_le_perronRoot_of_nonneg_le hprim_t R.matB_nonneg (fun i j ↦ by
      rw [realWeightedMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith [mul_nonneg (Real.exp_pos t).le (R.matA_nonneg i j)]) hmem
    rw [Complex.norm_real, Real.norm_of_nonneg R.perronEigB_nonneg] at hle
    exact ha.trans_le hle
  · obtain ⟨C, hC_pos, ρ, hρ, hpow_le⟩ :=
      Matrix.exists_norm_pow_le_of_perronRoot_lt (hb : R.matB.perronRoot < b)
    have hb_pos : 0 < b := lt_of_le_of_lt R.perronEigB_nonneg hb
    have hratio_lt : ρ / b < 1 := (div_lt_one hb_pos).mpr hρ.2
    have hratio_nn : 0 ≤ ρ / b := div_nonneg hρ.1.le hb_pos.le
    have hlim_pow : Tendsto (fun k : ℕ ↦
        ((Fintype.card (Fin m) : ℝ) * C) * (ρ / b) ^ k) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul _
    obtain ⟨k₀, hk₀⟩ :=
      (hlim_pow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    set k : ℕ := max k₀ 1
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right k₀ 1)
    have hratio_k : ((Fintype.card (Fin m) : ℝ) * C) * (ρ / b) ^ k < 1 / 2 := by
      refine lt_of_le_of_lt ?_ hk₀
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hratio_nn hratio_lt.le (le_max_left k₀ 1)) (by positivity)
    have hBk_row : ∀ i : Fin m, ∑ j : Fin m, (R.matB ^ k) i j < b ^ k := by
      intro i
      have hsum_le : ∑ j : Fin m, (R.matB ^ k) i j ≤
          (Fintype.card (Fin m) : ℝ) * C * ρ ^ k := by
        calc ∑ j : Fin m, (R.matB ^ k) i j
            ≤ ∑ _j : Fin m, C * ρ ^ k := Finset.sum_le_sum fun j _ ↦
              le_trans (le_abs_self _) (hpow_le k i j)
          _ = (Fintype.card (Fin m) : ℝ) * C * ρ ^ k := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hlt_bk : (Fintype.card (Fin m) : ℝ) * C * ρ ^ k < b ^ k := by
        have h1 : ((Fintype.card (Fin m) : ℝ) * C) * (ρ / b) ^ k < 1 := by linarith
        rw [div_pow, mul_div_assoc', div_lt_one (pow_pos hb_pos k)] at h1
        exact h1
      exact hsum_le.trans_lt hlt_bk
    have hev_rows : ∀ᶠ t : ℝ in atBot, ∀ i : Fin m,
        ∑ j : Fin m, ((R.realWeightedMatrix t) ^ k) i j < b ^ k := by
      rw [eventually_all]
      intro i
      have hlim_row : Tendsto (fun t : ℝ ↦ ∑ j : Fin m, ((R.realWeightedMatrix t) ^ k) i j)
          atBot (𝓝 (∑ j : Fin m, (R.matB ^ k) i j)) :=
        tendsto_fin_sum fun j ↦ R.tendsto_realWeightedMatrix_pow_atBot k i j
      exact hlim_row.eventually (gt_mem_nhds (hBk_row i))
    filter_upwards [hev_rows] with t ht
    have hpow_lt := Matrix.perronRoot_lt_of_pow_rowSum_lt (R.realWeightedMatrix_nonneg t) hk_pos ht
    exact lt_of_pow_lt_pow_left₀ k hb_pos.le hpow_lt

/-- `lim_{t → +∞} y(t) * e^{-t} = λ_A` (Section 6, lines 705–708). -/
theorem tendsto_perronEig_mul_exp_neg_atTop (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) :
    Tendsto (fun t : ℝ ↦ R.perronEig t * Real.exp (-t)) atTop (𝓝 R.perronEigA) := by
  have hlim := (R.swapAB.tendsto_perronEig_atBot (R.swapAB_isAdmissible hR)
    (R.swapAB_isPrimitive hprim)).comp tendsto_neg_atTop_atBot
  have heq : (R.swapAB.perronEig ∘ Neg.neg) = fun t : ℝ ↦ R.perronEig t * Real.exp (-t) := by
    ext t
    simp only [Function.comp_apply, R.swapAB_perronEig_neg hR hprim t]
    ring
  rwa [heq, R.swapAB_perronEigB] at hlim

/-- Convexity slope bound: `lim_{t → -∞} t * β(t) = 0` whenever `λ_B > 0`
(Section 6, line 751). -/
theorem tendsto_mul_logPerronSlope_atBot (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hB : 0 < R.perronEigB) :
    Tendsto (fun t : ℝ ↦ t * R.logPerronSlope t) atBot (𝓝 0) := by
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ Real.log (R.perronEig s)) := fun s ↦
    ((R.analyticAt_perronEig hR hprim s).differentiableAt.log
      (R.perronEig_pos hR hprim s).ne')
  have hderiv : ∀ s : ℝ, deriv (fun u : ℝ ↦ Real.log (R.perronEig u)) s = R.logPerronSlope s :=
    fun s ↦ by
      rw [logPerronSlope_def]
      exact ((R.analyticAt_perronEig hR hprim s).differentiableAt.hasDerivAt.log
        (R.perronEig_pos hR hprim s).ne').deriv
  have hlog_lim : Tendsto (fun t : ℝ ↦ Real.log (R.perronEig t)) atBot
      (𝓝 (Real.log R.perronEigB)) :=
    (Real.continuousAt_log hB.ne').tendsto.comp (R.tendsto_perronEig_atBot hR hprim)
  have hlog_half_lim : Tendsto (fun t : ℝ ↦ Real.log (R.perronEig (t / 2))) atBot
      (𝓝 (Real.log R.perronEigB)) :=
    hlog_lim.comp (tendsto_id.atBot_div_const two_pos)
  have hdiff_lim : Tendsto (fun t : ℝ ↦
      2 * (Real.log (R.perronEig (t / 2)) - Real.log (R.perronEig t))) atBot (𝓝 0) := by
    simpa [sub_self, mul_zero] using (hlog_half_lim.sub hlog_lim).const_mul 2
  have hneg_lim : Tendsto (fun t : ℝ ↦ -(t * R.logPerronSlope t)) atBot (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hdiff_lim
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have hβ_pos : 0 < R.logPerronSlope t := (R.logPerronSlope_mem_Ioo hR hprim t).1
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht.le hβ_pos.le)
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have ht_half : t < t / 2 := by linarith
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s : ℝ ↦ Real.log (R.perronEig s))
        ht_half hdiff.continuous.continuousOn hdiff.differentiableOn
      rw [hderiv c] at hslope
      have hβ_le : R.logPerronSlope t ≤ R.logPerronSlope c :=
        (R.strictMono_logPerronSlope hR hprim hc.1).le
      have hlen_pos : 0 < t / 2 - t := by linarith
      have hmul : R.logPerronSlope t * (t / 2 - t) ≤
          Real.log (R.perronEig (t / 2)) - Real.log (R.perronEig t) := by
        have h1 := mul_le_mul_of_nonneg_right hβ_le hlen_pos.le
        rw [hslope, div_mul_cancel₀ _ hlen_pos.ne'] at h1
        exact h1
      linarith
  simpa using hneg_lim.neg

/-- `U = 0` whenever `λ_B > 0` (Section 6, line 702). -/
theorem logPerronSlopeInf_eq_zero_of_perronEigB_pos (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hB : 0 < R.perronEigB) :
    R.logPerronSlopeInf = 0 := by
  have hlim1 : Tendsto R.logPerronSlope atBot (𝓝 0) := by
    have hprod := tendsto_inv_atBot_zero.mul (R.tendsto_mul_logPerronSlope_atBot hR hprim hB)
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    simp [inv_mul_cancel_left₀ ht.ne]
  exact tendsto_nhds_unique (R.tendsto_logPerronSlope_atBot hR hprim) hlim1

/-- Convexity slope bound: `lim_{t → +∞} t * (β(t) - 1) = 0` whenever `λ_A > 0`
(Section 6, line 764). -/
theorem tendsto_mul_sub_one_logPerronSlope_atTop (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hA : 0 < R.perronEigA) :
    Tendsto (fun t : ℝ ↦ t * (R.logPerronSlope t - 1)) atTop (𝓝 0) := by
  have hlim := (R.swapAB.tendsto_mul_logPerronSlope_atBot (R.swapAB_isAdmissible hR)
    (R.swapAB_isPrimitive hprim) (by simpa using hA)).comp tendsto_neg_atTop_atBot
  have heq : ((fun s : ℝ ↦ s * R.swapAB.logPerronSlope s) ∘ Neg.neg) =
      fun t : ℝ ↦ t * (R.logPerronSlope t - 1) := by
    ext t
    simp only [Function.comp_apply, R.swapAB_logPerronSlope_neg hR hprim t]
    ring
  rwa [heq] at hlim

/-- `V = 1` whenever `λ_A > 0` (Section 6, line 716). -/
theorem logPerronSlopeSup_eq_one_of_perronEigA_pos (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hA : 0 < R.perronEigA) :
    R.logPerronSlopeSup = 1 := by
  have hU' := R.swapAB.logPerronSlopeInf_eq_zero_of_perronEigB_pos
    (R.swapAB_isAdmissible hR) (R.swapAB_isPrimitive hprim) (by simpa using hA)
  rw [R.swapAB_logPerronSlopeInf hR hprim] at hU'
  linarith

/-- **Theorem 3**: for any admissible linear representation `R` whose
total matrix `A + B` is primitive and where both `A` and `B` have a nonzero eigenvalue
(`λ_A > 0` and `λ_B > 0`), the sequence of symbol counts `Y_n = |w|_a` satisfies a large
deviation property on `(0, 1)` with rate function `I(x) = -log (y(τ_x) / (λ * exp (x * τ_x)))`. -/
theorem primitive_hasLargeDeviationProperty_Ioo_zero_one (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hA : 0 < R.perronEigA) (hB : 0 < R.perronEigB) :
    HasLargeDeviationProperty
      (fun n ↦ (R.symbolMeasure n).map (Nat.cast : ℕ → ℝ))
      (R.logPerronSlope 0) 0 1 R.primitiveRate := by
  have hU := R.logPerronSlopeInf_eq_zero_of_perronEigB_pos hR hprim hB
  have hV := R.logPerronSlopeSup_eq_one_of_perronEigA_pos hR hprim hA
  have hldp := R.primitive_hasLargeDeviationProperty hR hprim
  rwa [hU, hV] at hldp

end BoundaryLimitsAndTheoremThree

/-! ### 3. Analyticity, Derivatives, Strict Convexity, and Boundary Limits of `I(x)` -/

section RatePropertiesOnZeroOne

/-- `τ_x` is real-analytic at every `x ∈ (U, V)` (Section 6, line 731). -/
theorem analyticAt_tiltParam (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    AnalyticAt ℝ R.tiltParam x := by
  set a : ℝ := R.tiltParam x
  have ha_eq : R.logPerronSlope a = x := R.logPerronSlope_tiltParam hR hprim hx
  have hβ_an : AnalyticAt ℝ R.logPerronSlope a := R.analyticAt_logPerronSlope hR hprim a
  have hγ_pos : 0 < R.logPerronCurvature a := R.logPerronCurvature_pos hR hprim a
  have hfderiv_eq : fderiv ℝ R.logPerronSlope a =
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (R.logPerronCurvature a) hγ_pos.ne') :
        ℝ →L[ℝ] ℝ) := by
    ext
    simp [hβ_an.differentiableAt.hasDerivAt.hasFDerivAt.fderiv, logPerronCurvature_def]
  set L : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (R.logPerronCurvature a) hγ_pos.ne')
  have hstrict : HasStrictFDerivAt R.logPerronSlope (L : ℝ →L[ℝ] ℝ) a := by
    rw [← hfderiv_eq]
    exact hβ_an.hasStrictFDerivAt
  have hloc_an : AnalyticAt ℝ (hstrict.localInverse R.logPerronSlope L a) x := by
    simpa [ha_eq] using hstrict.analyticAt_localInverse hβ_an
  refine hloc_an.congr ?_
  have hev_right := hstrict.eventually_right_inverse
  rw [ha_eq] at hev_right
  filter_upwards [hev_right] with y hy
  exact (R.tiltParam_eq_of_logPerronSlope_eq hR hprim hy).symm

/-- Derivative of the inverse `τ_x`: `τ'_x = (γ(τ_x))⁻¹ > 0` for `x ∈ (U, V)`. -/
theorem hasDerivAt_tiltParam (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    HasDerivAt R.tiltParam (R.logPerronCurvature (R.tiltParam x))⁻¹ x := by
  have hτ_diff : DifferentiableAt ℝ R.tiltParam x :=
    (R.analyticAt_tiltParam hR hprim hx).differentiableAt
  have hcomp : HasDerivAt (fun y : ℝ ↦ R.logPerronSlope (R.tiltParam y))
      (R.logPerronCurvature (R.tiltParam x) * deriv R.tiltParam x) x :=
    ((R.analyticAt_logPerronSlope hR hprim (R.tiltParam x)).differentiableAt.hasDerivAt).comp x
      hτ_diff.hasDerivAt
  have hev : (fun y : ℝ ↦ R.logPerronSlope (R.tiltParam y)) =ᶠ[𝓝 x] id := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact R.logPerronSlope_tiltParam hR hprim hy
  have hid := (hasDerivAt_id x).congr_of_eventuallyEq hev
  have hprod : R.logPerronCurvature (R.tiltParam x) * deriv R.tiltParam x = 1 :=
    hcomp.unique hid
  have hγ_ne : R.logPerronCurvature (R.tiltParam x) ≠ 0 :=
    (R.logPerronCurvature_pos hR hprim _).ne'
  have hd_eq : deriv R.tiltParam x = (R.logPerronCurvature (R.tiltParam x))⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  rw [← hd_eq]
  exact hτ_diff.hasDerivAt

/-- First derivative formula `I'(x) = τ_x` for every `x ∈ (U, V)` (Section 6, line 734). -/
theorem hasDerivAt_primitiveRate (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    HasDerivAt R.primitiveRate (R.tiltParam x) x := by
  have hτ := R.hasDerivAt_tiltParam hR hprim hx
  have hy_pos : 0 < R.perronEig (R.tiltParam x) := R.perronEig_pos hR hprim _
  have hlog_comp : HasDerivAt (fun y : ℝ ↦ Real.log (R.perronEig (R.tiltParam y)))
      (R.logPerronSlope (R.tiltParam x) * (R.logPerronCurvature (R.tiltParam x))⁻¹) x := by
    rw [logPerronSlope_def]
    exact (((R.analyticAt_perronEig hR hprim (R.tiltParam x)).differentiableAt.hasDerivAt.log
      hy_pos.ne')).comp x hτ
  have hmul : HasDerivAt (fun y : ℝ ↦ y * R.tiltParam y)
      (1 * R.tiltParam x + x * (R.logPerronCurvature (R.tiltParam x))⁻¹) x :=
    (hasDerivAt_id x).mul hτ
  have hcomb : HasDerivAt (fun y : ℝ ↦
      -(Real.log (R.perronEig (R.tiltParam y)) - Real.log (R.perronEig 0) - y * R.tiltParam y))
      (-(R.logPerronSlope (R.tiltParam x) * (R.logPerronCurvature (R.tiltParam x))⁻¹ -
        (1 * R.tiltParam x + x * (R.logPerronCurvature (R.tiltParam x))⁻¹))) x :=
    ((hlog_comp.sub_const _).sub hmul).neg
  have heq : R.primitiveRate = fun y : ℝ ↦
      -(Real.log (R.perronEig (R.tiltParam y)) - Real.log (R.perronEig 0) - y * R.tiltParam y) := by
    ext y
    have hy_p : 0 < R.perronEig (R.tiltParam y) := R.perronEig_pos hR hprim _
    have hlam_p : 0 < R.perronEig 0 := R.perronEig_pos hR hprim 0
    rw [primitiveRate_def, Real.log_div hy_p.ne'
      (mul_pos hlam_p (Real.exp_pos (y * R.tiltParam y))).ne',
      Real.log_mul hlam_p.ne' (Real.exp_pos (y * R.tiltParam y)).ne', Real.log_exp]
    ring
  rw [heq]
  have hval : -(R.logPerronSlope (R.tiltParam x) * (R.logPerronCurvature (R.tiltParam x))⁻¹ -
      (1 * R.tiltParam x + x * (R.logPerronCurvature (R.tiltParam x))⁻¹)) = R.tiltParam x := by
    rw [R.logPerronSlope_tiltParam hR hprim hx]; ring
  rwa [hval] at hcomb

/-- `I(x)` is strictly decreasing on `(U, β(0))` (Section 6, line 736). -/
theorem strictAntiOn_primitiveRate (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    StrictAntiOn R.primitiveRate (Set.Ioo R.logPerronSlopeInf (R.logPerronSlope 0)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx ↦ (R.hasDerivAt_primitiveRate hR hprim
      ⟨hx.1, hx.2.trans (R.beta_lt_logPerronSlopeSup hR hprim)⟩).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup :=
    ⟨hx.1, hx.2.trans (R.beta_lt_logPerronSlopeSup hR hprim)⟩
  rw [(R.hasDerivAt_primitiveRate hR hprim hx_mem).deriv]
  exact R.tiltParam_neg_of_lt hR hprim hx_mem hx.2

/-- `I(x)` is strictly increasing on `(β(0), V)` (Section 6, line 736). -/
theorem strictMonoOn_primitiveRate (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    StrictMonoOn R.primitiveRate (Set.Ioo (R.logPerronSlope 0) R.logPerronSlopeSup) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx ↦ (R.hasDerivAt_primitiveRate hR hprim
      ⟨(R.logPerronSlopeInf_lt_beta hR hprim).trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup :=
    ⟨(R.logPerronSlopeInf_lt_beta hR hprim).trans hx.1, hx.2⟩
  rw [(R.hasDerivAt_primitiveRate hR hprim hx_mem).deriv]
  exact R.tiltParam_pos_of_gt hR hprim hx_mem hx.1

/-- Second derivative formula `I''(x) = τ'_x = (γ(τ_x))⁻¹ > 0` on `(U, V)`
(Section 6, line 742). -/
theorem hasDerivAt_deriv_primitiveRate (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    HasDerivAt (deriv R.primitiveRate) (R.logPerronCurvature (R.tiltParam x))⁻¹ x := by
  have hev : deriv R.primitiveRate =ᶠ[𝓝 x] R.tiltParam := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (R.hasDerivAt_primitiveRate hR hprim hy).deriv
  exact (R.hasDerivAt_tiltParam hR hprim hx).congr_of_eventuallyEq hev

/-- `I(x)` is strictly convex on `(0, 1)` when `λ_A > 0` and `λ_B > 0`
(Section 6, line 743). -/
theorem strictConvexOn_primitiveRate (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (hA : 0 < R.perronEigA) (hB : 0 < R.perronEigB) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) R.primitiveRate := by
  have hU := R.logPerronSlopeInf_eq_zero_of_perronEigB_pos hR hprim hB
  have hV := R.logPerronSlopeSup_eq_one_of_perronEigA_pos hR hprim hA
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo (0 : ℝ) 1)
    (fun x hx ↦ (R.hasDerivAt_primitiveRate hR hprim
      (by rwa [hU, hV])).continuousAt.continuousWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Ioo] at hx hy
  have hx' : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by rwa [hU, hV]
  have hy' : y ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by rwa [hU, hV]
  rw [(R.hasDerivAt_primitiveRate hR hprim hx').deriv,
    (R.hasDerivAt_primitiveRate hR hprim hy').deriv]
  exact R.strictMonoOn_tiltParam hR hprim hx' hy' hxy

/-- `lim_{x → 0⁺} τ_x = -∞` when `λ_B > 0` (Section 6, line 747). -/
theorem tendsto_tiltParam_zero_right (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (hB : 0 < R.perronEigB) :
    Tendsto R.tiltParam (𝓝[>] (0 : ℝ)) atBot := by
  have hU := R.logPerronSlopeInf_eq_zero_of_perronEigB_pos hR hprim hB
  rw [tendsto_atBot]
  intro M
  have hβM : 0 < R.logPerronSlope M := by
    rw [← hU]; exact R.logPerronSlopeInf_lt_logPerronSlope hR hprim M
  filter_upwards [Ioo_mem_nhdsGT hβM] with x hx
  have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by
    rw [hU]
    exact ⟨hx.1, hx.2.trans (R.logPerronSlope_lt_logPerronSlopeSup hR hprim M)⟩
  by_contra hgt
  push Not at hgt
  have hle := (R.strictMono_logPerronSlope hR hprim).monotone hgt.le
  rw [R.logPerronSlope_tiltParam hR hprim hx_mem] at hle
  linarith [hx.2]

/-- `lim_{x → 1⁻} τ_x = +∞` when `λ_A > 0` (Section 6, line 760). -/
theorem tendsto_tiltParam_one_left (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (hA : 0 < R.perronEigA) :
    Tendsto R.tiltParam (𝓝[<] (1 : ℝ)) atTop := by
  have hV := R.logPerronSlopeSup_eq_one_of_perronEigA_pos hR hprim hA
  rw [tendsto_atTop]
  intro M
  have hβM : R.logPerronSlope M < 1 := by
    rw [← hV]; exact R.logPerronSlope_lt_logPerronSlopeSup hR hprim M
  filter_upwards [Ioo_mem_nhdsLT hβM] with x hx
  have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by
    rw [hV]
    exact ⟨(R.logPerronSlopeInf_lt_logPerronSlope hR hprim M).trans hx.1, hx.2⟩
  by_contra hlt
  push Not at hlt
  have hge := (R.strictMono_logPerronSlope hR hprim).monotone hlt.le
  rw [R.logPerronSlope_tiltParam hR hprim hx_mem] at hge
  linarith [hx.1]

/-- Vertical left boundary tangent `lim_{x → 0⁺} I'(x) = -∞` (Section 6, line 739). -/
theorem tendsto_deriv_primitiveRate_zero_right (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hB : 0 < R.perronEigB) :
    Tendsto (deriv R.primitiveRate) (𝓝[>] (0 : ℝ)) atBot := by
  have hU := R.logPerronSlopeInf_eq_zero_of_perronEigB_pos hR hprim hB
  refine (R.tendsto_tiltParam_zero_right hR hprim hB).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (R.beta_lt_logPerronSlopeSup hR hprim |>.trans'
    (R.logPerronSlope_mem_Ioo hR hprim 0).1)] with x hx
  have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by
    rw [hU]; exact hx
  exact (R.hasDerivAt_primitiveRate hR hprim hx_mem).deriv.symm

/-- Vertical right boundary tangent `lim_{x → 1⁻} I'(x) = +∞` (Section 6, line 740). -/
theorem tendsto_deriv_primitiveRate_one_left (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hA : 0 < R.perronEigA) :
    Tendsto (deriv R.primitiveRate) (𝓝[<] (1 : ℝ)) atTop := by
  have hV := R.logPerronSlopeSup_eq_one_of_perronEigA_pos hR hprim hA
  refine (R.tendsto_tiltParam_one_left hR hprim hA).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (R.logPerronSlope_mem_Ioo hR hprim 0).2] with x hx
  have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by
    rw [hV]
    exact ⟨(R.logPerronSlopeInf_lt_beta hR hprim).trans hx.1, hx.2⟩
  exact (R.hasDerivAt_primitiveRate hR hprim hx_mem).deriv.symm

/-- Left boundary limit `lim_{x → 0⁺} I(x) = log (λ / λ_B)` (Section 6, line 756). -/
theorem tendsto_primitiveRate_zero_right (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hB : 0 < R.perronEigB) :
    Tendsto R.primitiveRate (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log (R.perronEig 0 / R.perronEigB))) := by
  have hU := R.logPerronSlopeInf_eq_zero_of_perronEigB_pos hR hprim hB
  have hτ_bot := R.tendsto_tiltParam_zero_right hR hprim hB
  have hy_lim : Tendsto (fun x : ℝ ↦ Real.log (R.perronEig (R.tiltParam x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log R.perronEigB)) :=
    ((Real.continuousAt_log hB.ne').tendsto.comp (R.tendsto_perronEig_atBot hR hprim)).comp hτ_bot
  have hxτ_lim : Tendsto (fun x : ℝ ↦ x * R.tiltParam x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := ((R.tendsto_mul_logPerronSlope_atBot hR hprim hB).comp hτ_bot)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (R.logPerronSlope_mem_Ioo hR hprim 0).1] with x hx
    have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by
      rw [hU]
      exact ⟨hx.1, hx.2.trans (R.beta_lt_logPerronSlopeSup hR hprim)⟩
    simp only [Function.comp_apply, R.logPerronSlope_tiltParam hR hprim hx_mem]
    ring
  have hcomb : Tendsto (fun x : ℝ ↦
      -Real.log (R.perronEig (R.tiltParam x)) + Real.log (R.perronEig 0) + x * R.tiltParam x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.log R.perronEigB + Real.log (R.perronEig 0) + 0)) :=
    (hy_lim.neg.add tendsto_const_nhds).add hxτ_lim
  have htarget : -Real.log R.perronEigB + Real.log (R.perronEig 0) + 0 =
      Real.log (R.perronEig 0 / R.perronEigB) := by
    rw [Real.log_div (R.perronEig_pos hR hprim 0).ne' hB.ne']
    ring
  rw [htarget] at hcomb
  refine hcomb.congr fun x ↦ ?_
  have hy_p : 0 < R.perronEig (R.tiltParam x) := R.perronEig_pos hR hprim _
  have hlam_p : 0 < R.perronEig 0 := R.perronEig_pos hR hprim 0
  rw [primitiveRate_def, Real.log_div hy_p.ne'
    (mul_pos hlam_p (Real.exp_pos (x * R.tiltParam x))).ne',
    Real.log_mul hlam_p.ne' (Real.exp_pos (x * R.tiltParam x)).ne', Real.log_exp]
  ring

/-- Right boundary limit `lim_{x → 1⁻} I(x) = log (λ / λ_A)` (Section 6, line 769). -/
theorem tendsto_primitiveRate_one_left (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (hA : 0 < R.perronEigA) :
    Tendsto R.primitiveRate (𝓝[<] (1 : ℝ))
      (𝓝 (Real.log (R.perronEig 0 / R.perronEigA))) := by
  have hV := R.logPerronSlopeSup_eq_one_of_perronEigA_pos hR hprim hA
  have hR' := R.swapAB_isAdmissible hR
  have hprim' := R.swapAB_isPrimitive hprim
  have hsub_map : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      simp [sub_pos.mpr hx]
  have hlim := (R.swapAB.tendsto_primitiveRate_zero_right hR' hprim' (by simpa using hA)).comp
    hsub_map
  have hlam_eq : R.swapAB.perronEig 0 = R.perronEig 0 := by
    rw [show (0 : ℝ) = -(0 : ℝ) by ring, R.swapAB_perronEig_neg hR hprim 0, neg_zero,
      Real.exp_zero, one_mul]
  rw [hlam_eq, swapAB_perronEigB] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (R.logPerronSlope_mem_Ioo hR hprim 0).2] with x hx
  have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup := by
    rw [hV]
    exact ⟨(R.logPerronSlopeInf_lt_beta hR hprim).trans hx.1, hx.2⟩
  simp only [Function.comp_apply, R.swapAB_primitiveRate_one_sub hR hprim hx_mem]

end RatePropertiesOnZeroOne

end RationalLinearRep

/-! ### 4. Intended-Domain Non-Vacuity Witness and Defective-`B` Counterexample -/

section ConcreteWitnesses

/-- Concrete intended-domain witness for Theorem 3:
`finTwoMarkovRep` (`A = [[1/3, 1/3], [1/2, 0]]`, `B = [[1/6, 1/6], [0, 1/2]]`) has primitive
total matrix `A + B = [[1/2, 1/2], [1/2, 1/2]]` and `λ_A > 0`, `λ_B > 0`, so `Y_n` satisfies
the large deviation property on the full interval `(0, 1)`. -/
theorem finTwoMarkovRep_hasLargeDeviationProperty_Ioo_zero_one :
    HasLargeDeviationProperty
      (fun n ↦ (finTwoMarkovRep.symbolMeasure n).map (Nat.cast : ℕ → ℝ))
      (finTwoMarkovRep.logPerronSlope 0) 0 1 finTwoMarkovRep.primitiveRate := by
  have hprim : finTwoMarkovRep.totalMatrix.IsPrimitive := by
    refine ⟨finTwoMarkovRep.totalMatrix_nonneg, 1, zero_lt_one, fun i j ↦ ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;>
      norm_num [finTwoMarkovRep_matA, finTwoMarkovRep_matB, RationalLinearRep.totalMatrix_def]
  have hA : 0 < finTwoMarkovRep.perronEigA := by
    rw [finTwoMarkovRep.perronEigA_pos_iff_exists_eigenvalue_ne_zero isAdmissible_finTwoMarkovRep]
    set lamA : ℝ := (1 + Real.sqrt 7) / 6
    have hlamA_pos : 0 < lamA := by positivity
    refine ⟨(lamA : ℂ), ?_, Complex.ofReal_ne_zero.mpr hlamA_pos.ne'⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun j ↦ if j = 0 then (((1 + Real.sqrt 7) / 3 : ℝ) : ℂ) else 1,
      fun h0 ↦ by have h1 := congrFun h0 1; norm_num at h1, ?_⟩
    ext i; fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finTwoMarkovRep_matA,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.zero_eta, Fin.isValue, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      exact_mod_cast (by dsimp [lamA]; nlinarith :
        (1 / 3 : ℝ) * ((1 + Real.sqrt 7) / 3) + (1 / 3 : ℝ) * 1 =
          lamA * ((1 + Real.sqrt 7) / 3))
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finTwoMarkovRep_matA,
        Matrix.map_apply, Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.isValue, one_ne_zero, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast (by dsimp [lamA]; ring :
        (1 / 2 : ℝ) * ((1 + Real.sqrt 7) / 3) + (0 : ℝ) * 1 = lamA * 1)
  have hB : 0 < finTwoMarkovRep.perronEigB := by
    rw [finTwoMarkovRep.perronEigB_pos_iff_exists_eigenvalue_ne_zero isAdmissible_finTwoMarkovRep]
    refine ⟨(1 / 2 : ℂ), ?_, div_ne_zero (by norm_num) (by norm_num)⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun j ↦ if j = 0 then (1 : ℂ) else 2,
      fun h0 ↦ by have h1 := congrFun h0 0; norm_num at h1, ?_⟩
    ext i; fin_cases i <;>
      norm_num [finTwoMarkovRep_matB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact finTwoMarkovRep.primitive_hasLargeDeviationProperty_Ioo_zero_one
    isAdmissible_finTwoMarkovRep hprim hA hB

/-- A concrete `2 × 2` primitive rational model with defective `B = [[1, 1], [0, 1]]` and
`A = [[1, 0], [1, 0]]`, satisfying all hypotheses of Theorem 3 (`A + B = [[2, 1], [1, 1]] > 0`,
`λ_A ≥ 1 > 0`, `λ_B = 1 > 0`). -/
def finTwoDefectiveBRep : RationalLinearRep 2 where
  init := ![1, 1]
  matA := Matrix.of ![![(1 : ℝ), 0], ![1, 0]]
  matB := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  final := ![1, 1]
  init_nonneg := fun i ↦ by fin_cases i <;> norm_num
  matA_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  matB_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  final_nonneg := fun i ↦ by fin_cases i <;> norm_num

theorem isPrimitive_finTwoDefectiveBRep : finTwoDefectiveBRep.totalMatrix.IsPrimitive := by
  refine ⟨finTwoDefectiveBRep.totalMatrix_nonneg, 1, zero_lt_one, fun i j ↦ ?_⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;>
    norm_num [finTwoDefectiveBRep, RationalLinearRep.totalMatrix_def]

theorem isAdmissible_finTwoDefectiveBRep : finTwoDefectiveBRep.IsAdmissible where
  matA_ne_zero := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [finTwoDefectiveBRep] at this
  matB_ne_zero := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num [finTwoDefectiveBRep] at this
  exists_pos_word := fun n hn ↦ by
    rw [finTwoDefectiveBRep.exists_pos_seriesWeight_iff_totalWeight_pos n]
    have hpos1 : ∀ a b : Fin 2, 0 < finTwoDefectiveBRep.totalMatrix a b := fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        norm_num [finTwoDefectiveBRep, RationalLinearRep.totalMatrix_def]
    rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨d, rfl⟩
    clear hn
    have hpow_n : ∀ i j : Fin 2, 0 < (finTwoDefectiveBRep.totalMatrix ^ (d + 1)) i j := by
      intro i j
      induction d generalizing i j with
      | zero => simpa using hpos1 i j
      | succ d ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        exact add_pos (mul_pos (ih i 0) (hpos1 0 j)) (mul_pos (ih i 1) (hpos1 1 j))
    simp only [RationalLinearRep.totalWeight_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hi0 : finTwoDefectiveBRep.init 0 = 1 := rfl
    have hi1 : finTwoDefectiveBRep.init 1 = 1 := rfl
    have hf0 : finTwoDefectiveBRep.final 0 = 1 := rfl
    have hf1 : finTwoDefectiveBRep.final 1 = 1 := rfl
    rw [hi0, hi1, hf0, hf1]
    linarith [hpow_n 0 0, hpow_n 0 1, hpow_n 1 0, hpow_n 1 1]

/-- **Section 6 proof-step counterexample**: in `finTwoDefectiveBRep`, `B = [[1, 1], [0, 1]]`
has Perron root `λ_B = 1 > 0` (`Matrix.perronRoot_fin_two_jordan`), yet no left and right
eigenvectors `v_B, u_B` of `B` for `λ_B` satisfy `v_B ⬝ᵥ u_B = 1` (since `B u = u` forces
`u 1 = 0` and `v B = v` forces `v 0 = 0`, giving `v ⬝ᵥ u = 0`). -/
theorem not_exists_biorthogonal_eigenvectors_finTwoDefectiveBRep :
    finTwoDefectiveBRep.perronEigB = 1 ∧
    ¬ ∃ (u v : Fin 2 → ℝ),
      finTwoDefectiveBRep.matB *ᵥ u = finTwoDefectiveBRep.perronEigB • u ∧
      v ᵥ* finTwoDefectiveBRep.matB = finTwoDefectiveBRep.perronEigB • v ∧
      v ⬝ᵥ u = 1 := by
  have hlamB : finTwoDefectiveBRep.perronEigB = 1 := by
    rw [RationalLinearRep.perronEigB_def]
    exact Matrix.perronRoot_fin_two_jordan
  refine ⟨hlamB, ?_⟩
  rintro ⟨u, v, hBu, hvB, hvu⟩
  rw [hlamB, one_smul] at hBu hvB
  have hu1 : u 1 = 0 := by
    have h0 := congrFun hBu 0
    simp only [finTwoDefectiveBRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  have hv0 : v 0 = 0 := by
    have h1 := congrFun hvB 1
    simp only [finTwoDefectiveBRep, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  rw [dotProduct, Fin.sum_univ_two, hu1, hv0] at hvu
  linarith

end ConcreteWitnesses

end Papers.arxiv_2306_07877
