module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "General Derivative-Free Optimization Methods under Global and Local Lipschitz
   Continuity of Gradients", arXiv:2311.16850, https://arxiv.org/abs/2311.16850v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16850/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2311_16850.LocalConvergence

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 7: Benchmark Objectives and Joint Intended-Domain Witnesses

Formalization of the Section 7 benchmark objective classes and non-vacuous joint intended-domain
witnesses (`arXiv:2311.16850v1`, lines 1039–1178) under standard Lean axioms, using
`EuclideanSpace ℝ (Fin n)` and Hilbert gradients `∇ f x`:

1. **Least-squares regression**:
   `leastSquaresObj A b x := ‖(Matrix.toEuclideanLin A) x - b‖ ^ 2`, exact gradient formula
   `2 • (Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) x - b)`, global
   `IsC11With · (2 * ‖Aᴴ * A‖)` under `Matrix.Norms.L2Operator` for `A ≠ 0`, and unconditional
   `IsC11` membership.
2. **Smooth nonconvex image restoration**:
   `logResidualObj A b x := ∑ i, Real.log (1 + ((Matrix.toEuclideanLin A) x - b) i ^ 2)`, exact
   gradient formula, global `IsC11With · (2 * ‖Aᵀ * A‖)` under the `L∞` matrix operator norm
   `Matrix.Norms.Operator` for `A ≠ 0`, and unconditional `IsC11` membership.
3. **General `C²` to `C^{1,1}` bridge and Rosenbrock function**:
   `isC11_of_contDiff_two` proving every `ContDiff ℝ 2` function belongs to `IsC11`, together with
   the `n`-dimensional Rosenbrock objective `rosenbrockObj n`, proof of `ContDiff ℝ 2` and
   `IsC11`, and proof that `rosenbrockObj n` fails `IsC11With · L` for every `L` when `2 ≤ n`.
4. **Joint intended-domain non-vacuity witnesses**:
   - `cylindricalQuad` (`x ↦ (1 / 2) * x 0 ^ 2` on `EuclideanSpace ℝ (Fin 2)`): exhibits the
     nonisolated local minimizer `3 • single 1 1` with KL exponent `M = 1, q = 1 / 2`, exact
     `centralFiniteDiff` recovery, and simultaneous non-vacuous inhabitation of global and local
     DFC, DFB, and GDF convergence and R-linear rate theorems with `∀ k, ∇ f (x k) ≠ 0`.
   - `quarticNorm` (`z ↦ (1 / 4) * ‖z‖ ^ 4` on `EuclideanSpace ℝ (Fin 1)`): establishes
     `HasKLExponentAt · 0 (2 ^ (3 / 2 : ℝ)) (3 / 4)` (`q = 3 / 4 ∈ (1 / 2, 1)`) and constructs a
     concrete `DFBParams 1` trajectory using `centralFiniteDiff` that proves `∀ k, ∇ f (x k) ≠ 0`
     and boundedness end-to-end, obtaining `0` as a cluster point via global DFB convergence and
     full convergence with the `O(k ^ (-1 / 2))` polynomial rate via the KL rate theorem.

## Main declarations

- `leastSquaresObj`, `leastSquaresObj_def`, `leastSquaresObj_gradient`,
  `leastSquaresObj_isC11With`, `leastSquaresObj_isC11`.
- `logResidualObj`, `logResidualObj_def`, `logResidualObj_gradient`, `logResidualObj_isC11With`,
  `logResidualObj_isC11`.
- `isC11_of_contDiff_two`, `rosenbrockObj`, `rosenbrockObj_def`, `rosenbrockObj_contDiff`,
  `rosenbrockObj_isC11`, `rosenbrockObj_not_isC11With`.
- `cylindricalQuad`, `cylindricalQuad_def`, `cylindricalQuad_isC11With`,
  `cylindricalQuad_nonisolated_isLocalMin`, `cylindricalQuad_hasKLExponentAt`,
  `centralFiniteDiff_cylindricalQuad_eq_gradient`.
- `cylindricalQuad_dfcParams`, `cylindricalQuad_dfc_witness`,
  `cylindricalQuad_dfc_joint_witness`.
- `cylindricalQuad_dfbParams`, `cylindricalQuad_gdfParams`,
  `cylindricalQuad_dfb_gdf_witness`, `cylindricalQuad_dfb_gdf_joint_witness`.
- `quarticNorm_hasKLExponentAt_zero`, `quarticNorm_dfbParams`, `quarticNorm_dfb_joint_witness`.

## Source correspondence

Read against `main.tex` Section 7 (`\label{sec:7}`, lines
1039–1178):

- Section 7.1(1) (`\label{least square}`, lines 1054–1058): `leastSquaresObj`,
  `leastSquaresObj_gradient`, `leastSquaresObj_isC11With`, `leastSquaresObj_isC11`.
- Section 7.1(2) (`\label{nonconvex}`, lines 1059–1066): `logResidualObj`,
  `logResidualObj_gradient`, `logResidualObj_isC11With`, `logResidualObj_isC11`.
- Section 7.2 (`\label{subsec 6.1}`, lines 1117–1131): `isC11_of_contDiff_two`,
  `rosenbrockObj`, `rosenbrockObj_contDiff`, `rosenbrockObj_isC11`,
  `rosenbrockObj_not_isC11With`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2311_16850

/-! ### 1. Section 7.1(1): Least-squares regression -/

section LeastSquaresBenchmark

open scoped Matrix.Norms.L2Operator

/-- Least-squares objective `f(x) = ‖A x - b‖ ^ 2` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def leastSquaresObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(Matrix.toEuclideanLin A) x - b‖ ^ 2

/-- Definitional equality unfolding `leastSquaresObj`. -/
lemma leastSquaresObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresObj A b x = ‖(Matrix.toEuclideanLin A) x - b‖ ^ 2 :=
  rfl

private lemma leastSquaresObj_contDiff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ContDiff ℝ 1 (leastSquaresObj A b) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hfn : leastSquaresObj A b = fun x ↦ ‖T x - b‖ ^ 2 := rfl
  rw [hfn]
  exact (contDiff_norm_sq ℝ).comp (T.contDiff.sub contDiff_const)

/-- Exact Hilbert gradient of `leastSquaresObj A b` at `x`:
`∇ (leastSquaresObj A b) x = 2 • ((Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) x - b))`.
-/
theorem leastSquaresObj_gradient {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (leastSquaresObj A b) x =
      2 • ((Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) x - b)) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun z ↦ ‖T z - b‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ (T x - b)).comp T) x :=
    (T.hasFDerivAt.sub_const b).norm_sq
  change HasFDerivAt (leastSquaresObj A b) (((2 : ℕ) • innerSL ℝ (T x - b)).comp T) x at hcomp
  have hdual : ((2 : ℕ) • innerSL ℝ (T x - b)).comp T =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (2 • ((Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) x - b))) := by
    ext v
    have hadj : ⟪(Matrix.toEuclideanLin Aᴴ) (T x - b), v⟫_ℝ =
        ⟪T x - b, (Matrix.toEuclideanLin A) v⟫_ℝ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply, two_smul, add_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    change ⟪T x - b, (Matrix.toEuclideanLin A) v⟫_ℝ +
        ⟪T x - b, (Matrix.toEuclideanLin A) v⟫_ℝ =
      ⟪(Matrix.toEuclideanLin Aᴴ) (T x - b) + (Matrix.toEuclideanLin Aᴴ) (T x - b), v⟫_ℝ
    rw [inner_add_left, hadj]
  rw [hdual] at hcomp
  exact (hasFDerivAt_iff_hasGradientAt.mp hcomp).gradient.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

/-- If `A ≠ 0`, `leastSquaresObj A b` is globally `C^{1,1}` with Lipschitz constant
`2 * ‖Aᴴ * A‖` under the `L²` operator norm (`Matrix.Norms.L2Operator`). -/
theorem leastSquaresObj_isC11With {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hA : A ≠ 0) :
    IsC11With (leastSquaresObj A b) (2 * ‖Aᴴ * A‖) := by
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hL_pos : 0 < 2 * ‖Aᴴ * A‖ := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self A]
    positivity
  refine ⟨leastSquaresObj_contDiff A b, hL_pos, fun x y ↦ ?_⟩
  rw [leastSquaresObj_gradient, leastSquaresObj_gradient]
  have hdiff :
      2 • (Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) x - b) -
        2 • (Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) y - b) =
      (2 : ℝ) • (Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) (x - y)) := by
    rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right, ← map_sub, two_smul, ← two_smul ℝ]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  let Tadj : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Aᴴ).toContinuousLinearMap
  have hT_bound : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖(Matrix.toEuclideanLin A) z‖ ≤ ‖A‖ * ‖z‖ := fun z ↦ by
    rw [Matrix.l2_opNorm_def A]; exact T.le_opNorm z
  have hTadj_bound : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖(Matrix.toEuclideanLin Aᴴ) w‖ ≤ ‖Aᴴ‖ * ‖w‖ := fun w ↦ by
    rw [Matrix.l2_opNorm_def Aᴴ]; exact Tadj.le_opNorm w
  calc 2 * ‖(Matrix.toEuclideanLin Aᴴ) ((Matrix.toEuclideanLin A) (x - y))‖
      ≤ 2 * (‖Aᴴ‖ * ‖(Matrix.toEuclideanLin A) (x - y)‖) :=
        mul_le_mul_of_nonneg_left (hTadj_bound _) (by norm_num)
    _ ≤ 2 * (‖Aᴴ‖ * (‖A‖ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT_bound _) (norm_nonneg _))
          (by norm_num)
    _ = 2 * (‖A‖ * ‖A‖) * ‖x - y‖ := by rw [Matrix.l2_opNorm_conjTranspose A]; ring
    _ = (2 * ‖Aᴴ * A‖) * ‖x - y‖ := by rw [Matrix.l2_opNorm_conjTranspose_mul_self A]

/-- Unconditionally, `leastSquaresObj A b` belongs to `IsC11` for any matrix `A` and vector `b`.
-/
theorem leastSquaresObj_isC11 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : IsC11 (leastSquaresObj A b) := by
  by_cases hA : A = 0
  · subst hA
    refine ⟨leastSquaresObj_contDiff 0 b, fun _ _ ↦ ⟨1, zero_lt_one, fun x _ y _ ↦ ?_⟩⟩
    rw [leastSquaresObj_gradient, leastSquaresObj_gradient]
    simp [one_mul, norm_nonneg]
  · exact (leastSquaresObj_isC11With A b hA).isC11

end LeastSquaresBenchmark

/-! ### 2. Section 7.1(2): Smooth nonconvex image restoration -/

section LogResidualBenchmark

open scoped Matrix.Norms.Operator

/-- Smooth nonconvex image restoration objective `f(x) = ∑ i, log (1 + (A x - b)ᵢ ^ 2)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def logResidualObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.log (1 + ((Matrix.toEuclideanLin A) x - b) i ^ 2)

/-- Definitional equality unfolding `logResidualObj`. -/
lemma logResidualObj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    logResidualObj A b x = ∑ i : Fin n, Real.log (1 + ((Matrix.toEuclideanLin A) x - b) i ^ 2) :=
  rfl

private lemma logResidualObj_contDiff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ 1 (logResidualObj A b) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hfn : logResidualObj A b = fun x ↦
      ∑ i : Fin n, Real.log (1 + ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) (T x - b)) ^ 2) :=
    rfl
  rw [hfn]
  refine ContDiff.sum fun i _ ↦ ?_
  have hr : ContDiff ℝ 1
      (fun x ↦ 1 + ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) (T x - b)) ^ 2) :=
    contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp
      (T.contDiff.sub contDiff_const)).pow 2)
  exact hr.log fun x ↦ by positivity

/-- Exact Hilbert gradient of `logResidualObj A b` at `x`. -/
theorem logResidualObj_gradient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    ∇ (logResidualObj A b) x =
      (Matrix.toEuclideanLin Aᴴ) (WithLp.toLp 2 (fun i ↦
        2 * (((Matrix.toEuclideanLin A) x - b) i) /
          (1 + (((Matrix.toEuclideanLin A) x - b) i) ^ 2))) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  let r : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) (T z - b)
  let Lᵢ : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).comp T
  have hterm : ∀ i : Fin n, HasFDerivAt (fun z ↦ Real.log (1 + (r i z) ^ 2))
      ((2 * r i x / (1 + (r i x) ^ 2)) • Lᵢ i) x := fun i ↦ by
    have hr_deriv : HasFDerivAt (r i) (Lᵢ i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x (T.hasFDerivAt.sub_const b)
    have hsq_deriv : HasFDerivAt (fun z ↦ 1 + (r i z) ^ 2)
        (((2 : ℝ) * r i x) • Lᵢ i) x := by
      convert (hr_deriv.pow 2).const_add 1 using 1
      ext v
      simp [Lᵢ, smul_eq_mul]
    have hlog := (Real.hasDerivAt_log (by positivity : 1 + (r i x) ^ 2 ≠ 0)).comp_hasFDerivAt x
      hsq_deriv
    have heq_smul : ((1 + r i x ^ 2)⁻¹ • ((2 : ℝ) * r i x) • Lᵢ i) =
        (2 * r i x / (1 + (r i x) ^ 2)) • Lᵢ i := by
      rw [smul_smul]
      congr 1
      ring
    rwa [heq_smul] at hlog
  have hsum : HasFDerivAt (logResidualObj A b)
      (∑ i : Fin n, (2 * r i x / (1 + (r i x) ^ 2)) • Lᵢ i) x := by
    have h1 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i
    change HasFDerivAt (logResidualObj A b) _ x at h1
    exact h1
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ 2 * r i x / (1 + (r i x) ^ 2))
  have hdual : (∑ i : Fin n, (2 * r i x / (1 + (r i x) ^ 2)) • Lᵢ i) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((Matrix.toEuclideanLin Aᴴ) w) := by
    ext v
    have hadj : ⟪(Matrix.toEuclideanLin Aᴴ) w, v⟫_ℝ = ⟪w, (Matrix.toEuclideanLin A) v⟫_ℝ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp only [sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    rw [hadj, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : (Lᵢ i) v = ((Matrix.toEuclideanLin A) v) i := rfl
    have hw : w i = 2 * r i x / (1 + (r i x) ^ 2) := rfl
    rw [hL, RCLike.inner_apply, starRingEnd_apply, star_trivial, hw]
    ring
  rw [hdual] at hsum
  exact (hasFDerivAt_iff_hasGradientAt.mp hsum).gradient.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

private lemma linfty_opNorm_row_sum_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, |M i j| ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (∑ j : Fin n, ‖M i j‖₊) ≤
      (Finset.univ : Finset (Fin n)).sup fun r : Fin n ↦ ∑ j : Fin n, ‖M r j‖₊ :=
    Finset.le_sup (f := fun r : Fin n ↦ ∑ j : Fin n, ‖M r j‖₊) (Finset.mem_univ i)
  have hreal : ((∑ j : Fin n, ‖M i j‖₊ : NNReal) : ℝ) ≤
      (((Finset.univ : Finset (Fin n)).sup
        fun r : Fin n ↦ ∑ j : Fin n, ‖M r j‖₊ : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hreal

private lemma abs_two_div_one_add_sq_sub_le (s t : ℝ) :
    |2 * s / (1 + s ^ 2) - 2 * t / (1 + t ^ 2)| ≤ 2 * |s - t| := by
  have hs : 0 < 1 + s ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hden : 0 < (1 + s ^ 2) * (1 + t ^ 2) := mul_pos hs ht
  have heq : 2 * s / (1 + s ^ 2) - 2 * t / (1 + t ^ 2) =
      2 * (s - t) * (1 - s * t) / ((1 + s ^ 2) * (1 + t ^ 2)) := by
    field_simp [hs.ne', ht.ne']; ring
  rw [heq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have h1st : |1 - s * t| ≤ (1 + s ^ 2) * (1 + t ^ 2) := by
    have htri : |1 - s * t| ≤ 1 + |s| * |t| := by
      simpa [abs_one, abs_mul] using abs_sub (1 : ℝ) (s * t)
    have hst : |s| * |t| ≤ s ^ 2 + t ^ 2 := by
      nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
    nlinarith [show (1 + s ^ 2) * (1 + t ^ 2) = 1 + s ^ 2 + t ^ 2 + s ^ 2 * t ^ 2 by ring,
      sq_nonneg (s * t)]
  calc |2 * (s - t) * (1 - s * t)|
      = 2 * |s - t| * |1 - s * t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * |s - t| * ((1 + s ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left h1st (by positivity)

private lemma inner_symm_matrix_le_linfty_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : Mᵀ = M) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (Matrix.toEuclideanLin M) z⟫_ℝ ≤ ‖M‖ * ‖z‖ ^ 2 := by
  have hinner : ⟪z, (Matrix.toEuclideanLin M) z⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, M i j * (z i * z j) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((Matrix.toEuclideanLin M) z) i = ∑ j : Fin n, M i j * z j := rfl
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hcoord, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, M i j * (z i * z j) ≤
      ∑ i : Fin n, ∑ j : Fin n, |M i j| * ((z i ^ 2 + z j ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : M i j * (z i * z j) ≤ |M i j| * (|z i| * |z j|) := by
      calc M i j * (z i * z j) ≤ |M i j * (z i * z j)| := le_abs_self _
        _ = |M i j| * (|z i| * |z j|) := by rw [abs_mul, abs_mul]
    have h2 : |z i| * |z j| ≤ (z i ^ 2 + z j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, |M i j| * ((z i ^ 2 + z j ^ 2) / 2) =
      (1 / 2 : ℝ) * (∑ i : Fin n, z i ^ 2 * (∑ j : Fin n, |M i j|) +
        ∑ j : Fin n, z j ^ 2 * (∑ i : Fin n, |M i j|)) := by
    have hsum1 : ∑ i : Fin n, ∑ j : Fin n, |M i j| * ((z i ^ 2 + z j ^ 2) / 2) =
        ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (z i ^ 2 * |M i j| + z j ^ 2 * |M i j|) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hrow : ∑ i : Fin n, z i ^ 2 * (∑ j : Fin n, |M i j|) ≤ ‖M‖ * ∑ i : Fin n, z i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm ‖M‖ (z i ^ 2)]
    exact mul_le_mul_of_nonneg_left (linfty_opNorm_row_sum_le M i) (sq_nonneg _)
  have hcol : ∑ j : Fin n, z j ^ 2 * (∑ i : Fin n, |M i j|) ≤ ‖M‖ * ∑ j : Fin n, z j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm ‖M‖ (z j ^ 2)]
    have hsum_sym : ∑ i : Fin n, |M i j| = ∑ i : Fin n, |M j i| :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show M i j = M j i by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hM j) i]
    rw [hsum_sym]
    exact mul_le_mul_of_nonneg_left (linfty_opNorm_row_sum_le M j) (sq_nonneg _)
  have hnorm_sq : ∑ i : Fin n, z i ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hinner]
  calc ∑ i : Fin n, ∑ j : Fin n, M i j * (z i * z j)
      ≤ (1 / 2 : ℝ) * (∑ i : Fin n, z i ^ 2 * (∑ j : Fin n, |M i j|) +
          ∑ j : Fin n, z j ^ 2 * (∑ i : Fin n, |M i j|)) := hsum_le.trans_eq hsplit
    _ ≤ (1 / 2 : ℝ) * (‖M‖ * ∑ i : Fin n, z i ^ 2 + ‖M‖ * ∑ j : Fin n, z j ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hrow hcol) (by norm_num)
    _ = ‖M‖ * ‖z‖ ^ 2 := by rw [hnorm_sq]; ring

/-- If `A ≠ 0`, `logResidualObj A b` is globally `C^{1,1}` with Lipschitz constant
`2 * ‖Aᵀ * A‖` under the `L∞` matrix operator norm (`Matrix.Norms.Operator`). -/
theorem logResidualObj_isC11With {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (hA : A ≠ 0) :
    IsC11With (logResidualObj A b) (2 * ‖Aᵀ * A‖) := by
  have hAnz : ∃ i j : Fin n, A i j ≠ 0 := by
    by_contra hnone; apply hA; ext i j; by_contra hij; exact hnone ⟨i, j, hij⟩
  rcases hAnz with ⟨i₀, j₀, hij₀⟩
  have hATA_ne : Aᵀ * A ≠ 0 := by
    intro hzero
    have hdiag0 : (Aᵀ * A) j₀ j₀ = 0 := by rw [hzero]; rfl
    have hsum_pos : 0 < (Aᵀ * A) j₀ j₀ := by
      rw [Matrix.mul_apply]
      have hterm : 0 < (Aᵀ j₀ i₀) * (A i₀ j₀) := by
        rw [Matrix.transpose_apply, ← sq]; exact sq_pos_iff.mpr hij₀
      exact hterm.trans_le (Finset.single_le_sum (f := fun k : Fin n ↦ Aᵀ j₀ k * A k j₀)
        (fun k _ ↦ by rw [Matrix.transpose_apply, ← sq]; exact sq_nonneg _)
        (Finset.mem_univ i₀))
    linarith
  have hATA_pos : 0 < ‖Aᵀ * A‖ := norm_pos_iff.mpr hATA_ne
  refine ⟨logResidualObj_contDiff A b, by positivity, fun x y ↦ ?_⟩
  rw [logResidualObj_gradient, logResidualObj_gradient, ← map_sub]
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hsym : (Aᵀ * A)ᵀ = Aᵀ * A := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hTz_sq : ∀ z : EuclideanSpace ℝ (Fin n), ‖T z‖ ^ 2 ≤ ‖Aᵀ * A‖ * ‖z‖ ^ 2 := fun z ↦ by
    have hadj : ⟪(Matrix.toEuclideanLin A) z, (Matrix.toEuclideanLin A) z⟫_ℝ =
        ⟪z, (Matrix.toEuclideanLin (Aᵀ * A)) z⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A),
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      change ⟪z, (Matrix.toLpLin 2 2 Aᵀ) ((Matrix.toLpLin 2 2 A) z)⟫_ℝ =
        ⟪z, (Matrix.toLpLin 2 2 (Aᵀ * A)) z⟫_ℝ
      rw [Matrix.toLpLin_mul_same]; rfl
    rw [← real_inner_self_eq_norm_sq, show T z = (Matrix.toEuclideanLin A) z from rfl, hadj]
    exact inner_symm_matrix_le_linfty_opNorm (Aᵀ * A) hsym z
  have hT_op : ‖T‖ ≤ Real.sqrt ‖Aᵀ * A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun z ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc ‖T z‖ ^ 2 ≤ ‖Aᵀ * A‖ * ‖z‖ ^ 2 := hTz_sq z
      _ = (Real.sqrt ‖Aᵀ * A‖ * ‖z‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hATA_pos.le]
  have hTadj_op : ‖T.adjoint‖ ≤ Real.sqrt ‖Aᵀ * A‖ := by
    rw [ContinuousLinearMap.adjoint.norm_map T]; exact hT_op
  let wx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦
    2 * (((Matrix.toEuclideanLin A) x - b) i) / (1 + (((Matrix.toEuclideanLin A) x - b) i) ^ 2))
  let wy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦
    2 * (((Matrix.toEuclideanLin A) y - b) i) / (1 + (((Matrix.toEuclideanLin A) y - b) i) ^ 2))
  have hw_le : ‖wx - wy‖ ≤ 2 * ‖T (x - y)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : |wx i - wy i| ≤ 2 * |T (x - y) i| := by
      have hsub_i : ((Matrix.toEuclideanLin A) x - b) i - ((Matrix.toEuclideanLin A) y - b) i =
          T (x - y) i := by
        change ((Matrix.toEuclideanLin A) x) i - b i - (((Matrix.toEuclideanLin A) y) i - b i) =
          ((Matrix.toEuclideanLin A) (x - y)) i
        rw [map_sub]; simp [PiLp.sub_apply]
      change |2 * ((Matrix.toEuclideanLin A) x - b) i /
          (1 + ((Matrix.toEuclideanLin A) x - b) i ^ 2) -
        2 * ((Matrix.toEuclideanLin A) y - b) i /
          (1 + ((Matrix.toEuclideanLin A) y - b) i ^ 2)| ≤ 2 * |T (x - y) i|
      rw [← hsub_i]
      exact abs_two_div_one_add_sq_sub_le
        (((Matrix.toEuclideanLin A) x - b) i) (((Matrix.toEuclideanLin A) y - b) i)
    calc ‖(wx - wy) i‖ ^ 2 = |wx i - wy i| ^ 2 := by rw [Real.norm_eq_abs]; rfl
      _ ≤ (2 * |T (x - y) i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      _ = 2 ^ 2 * ‖T (x - y) i‖ ^ 2 := by rw [Real.norm_eq_abs]; ring
  have hTadj_eq : (Matrix.toEuclideanLin Aᴴ) (wx - wy) = T.adjoint (wx - wy) := by
    ext i; rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
  calc ‖(Matrix.toEuclideanLin Aᴴ) (wx - wy)‖
      = ‖T.adjoint (wx - wy)‖ := by rw [hTadj_eq]
    _ ≤ ‖T.adjoint‖ * ‖wx - wy‖ := T.adjoint.le_opNorm _
    _ ≤ Real.sqrt ‖Aᵀ * A‖ * (2 * ‖T (x - y)‖) :=
        mul_le_mul hTadj_op hw_le (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ‖Aᵀ * A‖ * (2 * (Real.sqrt ‖Aᵀ * A‖ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT_op (norm_nonneg _)))
          (by norm_num)) (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt ‖Aᵀ * A‖ * Real.sqrt ‖Aᵀ * A‖) * ‖x - y‖ := by ring
    _ = (2 * ‖Aᵀ * A‖) * ‖x - y‖ := by rw [Real.mul_self_sqrt hATA_pos.le]

/-- Unconditionally, `logResidualObj A b` belongs to `IsC11` for any square matrix `A` and vector
`b`. -/
theorem logResidualObj_isC11 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : IsC11 (logResidualObj A b) := by
  by_cases hA : A = 0
  · subst hA
    refine ⟨logResidualObj_contDiff 0 b, fun _ _ ↦ ⟨1, zero_lt_one, fun x _ y _ ↦ ?_⟩⟩
    rw [logResidualObj_gradient, logResidualObj_gradient]
    simp [one_mul, norm_nonneg]
  · exact (logResidualObj_isC11With A b hA).isC11

end LogResidualBenchmark

/-! ### 3. Section 7.2: `C² → C^{1,1}` bridge and Rosenbrock benchmark -/

section RosenbrockBenchmark

/-- Every `C²`-smooth function on `EuclideanSpace ℝ (Fin n)` belongs to `IsC11`. -/
theorem isC11_of_contDiff_two {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) : IsC11 f := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  let Φ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hloc : LocallyLipschitz (∇ f) := (Φ.contDiff.comp hfderiv).locallyLipschitz
  refine isC11_iff_locally_lipschitz_gradient.mpr ⟨hf1, fun x ↦ ?_⟩
  obtain ⟨K, t, ht, hlip⟩ := hloc x
  refine ⟨t, ht, max (K : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u hu v hv ↦ ?_⟩
  have hdist := hlip.dist_le_mul u hu v hv
  rw [dist_eq_norm, dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The `n`-dimensional Rosenbrock benchmark function
`f(x) = ∑ i : Fin (n - 1), (100 * (x_{i+1} - x_i ^ 2) ^ 2 + (x_i - 1) ^ 2)`. -/
noncomputable def rosenbrockObj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    (100 * (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ ^ 2) ^ 2 +
      (x ⟨i.1, by omega⟩ - 1) ^ 2)

/-- Definitional equality unfolding `rosenbrockObj`. -/
lemma rosenbrockObj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    rosenbrockObj n x =
      ∑ i : Fin (n - 1),
        (100 * (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ ^ 2) ^ 2 +
          (x ⟨i.1, by omega⟩ - 1) ^ 2) :=
  rfl

/-- `rosenbrockObj n` is `C²`-smooth on `EuclideanSpace ℝ (Fin n)` for every `n : ℕ`. -/
theorem rosenbrockObj_contDiff (n : ℕ) : ContDiff ℝ 2 (rosenbrockObj n) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have hp1 : ContDiff ℝ 2
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨i.1 + 1, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.1 + 1, by omega⟩).contDiff
  have hp0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨i.1, by omega⟩) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.1, by omega⟩).contDiff
  exact (contDiff_const.mul ((hp1.sub (hp0.pow 2)).pow 2)).add ((hp0.sub contDiff_const).pow 2)

/-- `rosenbrockObj n` belongs to `IsC11` for every `n : ℕ`. -/
theorem rosenbrockObj_isC11 (n : ℕ) : IsC11 (rosenbrockObj n) :=
  isC11_of_contDiff_two (rosenbrockObj_contDiff n)

/-- For `n ≥ 2`, `rosenbrockObj n` does not have a globally Lipschitz continuous gradient
(`¬ IsC11With (rosenbrockObj n) L` for every `L : ℝ`). -/
theorem rosenbrockObj_not_isC11With {n : ℕ} (hn : 2 ≤ n) :
    ∀ L : ℝ, ¬ IsC11With (rosenbrockObj n) L := by
  intro L hL
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have hline_eq : ∀ t : ℝ,
      rosenbrockObj n (t • e₀) = 100 * t ^ 4 + (t - 1) ^ 2 + ((n - 2 : ℕ) : ℝ) := fun t ↦ by
    rw [rosenbrockObj_def]
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hfirst : 100 * ((t • e₀) ⟨i₀.1 + 1, by omega⟩ - (t • e₀) ⟨i₀.1, by omega⟩ ^ 2) ^ 2 +
        ((t • e₀) ⟨i₀.1, by omega⟩ - 1) ^ 2 = 100 * t ^ 4 + (t - 1) ^ 2 := by
      have h0 : (t • e₀) ⟨0, by omega⟩ = t := by simp [e₀]
      have h1 : (t • e₀) ⟨1, by omega⟩ = 0 := by
        simp [e₀, EuclideanSpace.single, show (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ by
          intro h; cases h]
      change 100 * ((t • e₀) ⟨1, by omega⟩ - (t • e₀) ⟨0, by omega⟩ ^ 2) ^ 2 +
        ((t • e₀) ⟨0, by omega⟩ - 1) ^ 2 = 100 * t ^ 4 + (t - 1) ^ 2
      rw [h0, h1]; ring
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        (100 * ((t • e₀) ⟨i.1 + 1, by omega⟩ - (t • e₀) ⟨i.1, by omega⟩ ^ 2) ^ 2 +
          ((t • e₀) ⟨i.1, by omega⟩ - 1) ^ 2) = ((n - 2 : ℕ) : ℝ) := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀,
          100 * ((t • e₀) ⟨i.1 + 1, by omega⟩ - (t • e₀) ⟨i.1, by omega⟩ ^ 2) ^ 2 +
            ((t • e₀) ⟨i.1, by omega⟩ - 1) ^ 2 = (1 : ℝ) := fun i hi ↦ by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have h_next : (t • e₀) ⟨i.1 + 1, by omega⟩ = 0 := by
          simp [e₀, EuclideanSpace.single, show (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega]
        have h_cur : (t • e₀) ⟨i.1, by omega⟩ = 0 := by
          simp [e₀, EuclideanSpace.single, show (⟨i.1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ by
            intro h; exact hi0 (congrArg Fin.val h)]
        rw [h_next, h_cur]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
        show n - 1 - 1 = n - 2 by omega]
    rw [hfirst, hrest]
  have hderiv_line : ∀ t : ℝ,
      ⟪∇ (rosenbrockObj n) (t • e₀), e₀⟫_ℝ = 400 * t ^ 3 + 2 * (t - 1) := fun t ↦ by
    have hdiff : DifferentiableAt ℝ (rosenbrockObj n) (t • e₀) :=
      (rosenbrockObj_contDiff n).differentiable (by norm_num) (t • e₀)
    have hfg := hdiff.hasGradientAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t := by
      simpa using (hasDerivAt_id t).smul_const e₀
    have h1 := hfg.comp_hasDerivAt t hline
    have hfn : (fun s : ℝ ↦ rosenbrockObj n (s • e₀)) =
        (fun s : ℝ ↦ 100 * s ^ 4 + (s - 1) ^ 2 + ((n - 2 : ℕ) : ℝ)) :=
      funext hline_eq
    have h2 : HasDerivAt (fun s : ℝ ↦ 100 * s ^ 4 + (s - 1) ^ 2 + ((n - 2 : ℕ) : ℝ))
        (400 * t ^ 3 + 2 * (t - 1)) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 100 * s ^ 4) (400 * t ^ 3) t := by
        convert (hasDerivAt_pow 4 t).const_mul 100 using 1
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1)) t := by
        convert ((hasDerivAt_id' t).sub_const 1).pow 2 using 1
        simp
      simpa using (hd1.add hd2).add_const ((n - 2 : ℕ) : ℝ)
    change HasDerivAt (fun s : ℝ ↦ rosenbrockObj n (s • e₀)) _ t at h1
    rw [hfn] at h1
    simpa [InnerProductSpace.toDual_apply_apply] using h1.unique h2
  have h0 : ⟪∇ (rosenbrockObj n) 0, e₀⟫_ℝ = -2 := by
    simpa using hderiv_line 0
  let t : ℝ := max L 1 + 1
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hL_lt : L < t := by dsimp [t]; linarith [le_max_left L 1]
  have h1_lt : 1 < t := by dsimp [t]; linarith [le_max_right L 1]
  have hcs : 400 * t ^ 3 + 2 * t ≤ ‖∇ (rosenbrockObj n) (t • e₀) - ∇ (rosenbrockObj n) 0‖ := by
    have hinner_diff : ⟪∇ (rosenbrockObj n) (t • e₀) - ∇ (rosenbrockObj n) 0, e₀⟫_ℝ =
        400 * t ^ 3 + 2 * t := by rw [inner_sub_left, hderiv_line t, h0]; ring
    calc 400 * t ^ 3 + 2 * t
        = ⟪∇ (rosenbrockObj n) (t • e₀) - ∇ (rosenbrockObj n) 0, e₀⟫_ℝ := hinner_diff.symm
      _ ≤ ‖∇ (rosenbrockObj n) (t • e₀) - ∇ (rosenbrockObj n) 0‖ * ‖e₀‖ :=
          real_inner_le_norm _ _
      _ = ‖∇ (rosenbrockObj n) (t • e₀) - ∇ (rosenbrockObj n) 0‖ := by rw [he₀, mul_one]
  have hlip := hL.2.2 (t • e₀) 0
  rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one] at hlip
  have hbound : 400 * t ^ 3 + 2 * t ≤ L * t := hcs.trans hlip
  have hsq_lt : L < 400 * t ^ 2 + 2 := by nlinarith
  nlinarith

end RosenbrockBenchmark

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Degenerate quadratic objective `f(x) = (1 / 2) * x₀ ^ 2` on `EuclideanSpace ℝ (Fin 2)`, whose
stationary set is the entire `x₁`-axis. -/
noncomputable def cylindricalQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * x 0 ^ 2

/-- Definitional equality unfolding `cylindricalQuad`. -/
lemma cylindricalQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    cylindricalQuad x = (1 / 2 : ℝ) * x 0 ^ 2 :=
  rfl

private lemma cylindricalQuad_contDiff : ContDiff ℝ 1 cylindricalQuad := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hfn : cylindricalQuad = fun x ↦ (1 / 2 : ℝ) * (π₀ x) ^ 2 := rfl
  rw [hfn]
  exact contDiff_const.mul (π₀.contDiff.pow 2)

private lemma cylindricalQuad_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ cylindricalQuad x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hd : HasFDerivAt cylindricalQuad (x 0 • π₀) x := by
    have hp := ((π₀.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
    change HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (π₀ y) ^ 2) (x 0 • π₀) x
    convert hp using 1
    ext v
    have hπ : ∀ y : EuclideanSpace ℝ (Fin 2), π₀ y = y 0 := fun _ ↦ rfl
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, hπ]
    ring
  have hdual : x 0 • π₀ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    ext v; simp [π₀, EuclideanSpace.inner_single_left]
  rw [hdual] at hd
  exact (hasFDerivAt_iff_hasGradientAt.mp hd).gradient.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

/-- `cylindricalQuad` belongs to `IsC11With · 1`. -/
theorem cylindricalQuad_isC11With : IsC11With cylindricalQuad 1 := by
  refine ⟨cylindricalQuad_contDiff, zero_lt_one, fun x y ↦ ?_⟩
  rw [cylindricalQuad_gradient, cylindricalQuad_gradient, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have he₀ : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [he₀, mul_one, one_mul]
  have hle : |(x - y) 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  simpa [PiLp.sub_apply] using hle

/-- `xBar := (3 : ℝ) • single 1 1` is a nonisolated local (indeed global) minimizer of
`cylindricalQuad`: every ball around `xBar` contains a distinct local minimizer with the same
objective value `0`. -/
theorem cylindricalQuad_nonisolated_isLocalMin :
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    IsLocalMin cylindricalQuad xBar ∧
      ∀ ε > 0, ∃ y ∈ Metric.ball xBar ε,
        y ≠ xBar ∧ IsLocalMin cylindricalQuad y ∧ cylindricalQuad y = cylindricalQuad xBar := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • e₁
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
  have hmin0 : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 = 0 →
      IsLocalMin cylindricalQuad z ∧ cylindricalQuad z = 0 := fun z hz ↦ by
    have hfz : cylindricalQuad z = 0 := by simp [cylindricalQuad, hz]
    exact ⟨Filter.Eventually.of_forall fun w ↦ by rw [hfz, cylindricalQuad]; positivity, hfz⟩
  refine ⟨(hmin0 xBar (by simp [xBar, e₁])).1, fun ε hε ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 2) := xBar + (ε / 2) • e₁
  have hy0 : y 0 = 0 := by simp [y, xBar, e₁]
  have hy_ball : y ∈ Metric.ball xBar ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), he₁, mul_one]
    linarith
  have hy_ne : y ≠ xBar := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [y, xBar, e₁] at h1
    linarith
  have hy_min := hmin0 y hy0
  have hx_min := hmin0 xBar (by simp [xBar, e₁])
  exact ⟨y, hy_ball, hy_ne, hy_min.1, hy_min.2.trans hx_min.2.symm⟩

/-- `cylindricalQuad` satisfies `HasKLExponentAt` at `3 • single 1 1` with constants `M = 1`
and `q = 1 / 2`. -/
theorem cylindricalQuad_hasKLExponentAt :
    HasKLExponentAt cylindricalQuad ((3 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      1 (1 / 2) := by
  let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hxBar : cylindricalQuad xBar = 0 := by simp [cylindricalQuad, xBar]
  refine ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, Set.univ, Filter.univ_mem,
    fun x _ _ _ ↦ ?_⟩
  have he₀ : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [hxBar, sub_zero, one_mul, cylindricalQuad, cylindricalQuad_gradient, norm_smul,
    Real.norm_eq_abs, he₀, mul_one, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨abs_nonneg _, ?_⟩
  rw [sq_abs]
  nlinarith [sq_nonneg (x 0)]

/-- Central finite differences recover `∇ cylindricalQuad x` exactly for every `x` and `δ > 0`.
-/
theorem centralFiniteDiff_cylindricalQuad_eq_gradient (x : EuclideanSpace ℝ (Fin 2))
    {δ : ℝ} (hδ : 0 < δ) :
    centralFiniteDiff cylindricalQuad x δ = ∇ cylindricalQuad x := by
  ext i
  rw [cylindricalQuad_gradient, centralFiniteDiff_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.single_eq_same, mul_one, cylindricalQuad,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hδ.ne']; ring
  · simp [cylindricalQuad, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]

/-! #### 4a. Global + Local DFC joint witness on `cylindricalQuad` -/

/-- Explicit `DFCParams 2` configuration on `cylindricalQuad` with `centralFiniteDiff`
starting at `x₀ := min (ξ / 2) 1 • single 0 1 + 3 • single 1 1`. -/
noncomputable def cylindricalQuad_dfcParams (ξ C : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) : DFCParams 2 where
  f := cylindricalQuad
  L := 1
  hf := cylindricalQuad_isC11With
  G := centralFiniteDiff cylindricalQuad
  hG := isGlobalGradApprox_centralFiniteDiff cylindricalQuad_isC11With
  x₀ := min (ξ / 2) 1 • EuclideanSpace.single 0 (1 : ℝ) +
    (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  δ₀ := min Δ 1
  hδ₀ := lt_min hΔ zero_lt_one
  C₀ := max C 2
  hC₀ := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  θ := 1 / 2
  hθ := ⟨by norm_num, by norm_num⟩
  μ := 3
  hμ := by norm_num
  r := 2
  hr := by norm_num
  κ := 1
  hκ := zero_lt_one

private lemma cylindricalQuad_dfcRun_closed_form (ξ C : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    let p := cylindricalQuad_dfcParams ξ C hΔ
    let run := dfcRun p
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    let c₀ : ℝ := max C 2
    let a₀ : ℝ := min (ξ / 2) 1
    ∀ k : ℕ, run.x k = ((1 - 1 / c₀) ^ k * a₀) • e₀ + xBar ∧ run.Cseq k = c₀ := by
  intro p run e₀ xBar c₀ a₀ k
  have hc₀_ge : 2 ≤ c₀ := le_max_right C 2
  have hc₀_pos : 0 < c₀ := by linarith
  have hxBar_0 : xBar 0 = 0 := by simp [xBar]
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, run.hx₀, run.hC₀]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihx, ihC⟩
    have hg_eq : run.g k = ((1 - 1 / c₀) ^ k * a₀) • e₀ := by
      rw [run.hg_eq k]
      change centralFiniteDiff cylindricalQuad (run.x k) (run.δ (k + 1)) = _
      rw [centralFiniteDiff_cylindricalQuad_eq_gradient (run.x k) (run.hδ_pos (k + 1)),
        cylindricalQuad_gradient, ihx]
      simp [e₀, hxBar_0]
    have hsuff : p.f (run.x k - (p.κ / run.Cseq k) • run.g k) ≤
        p.f (run.x k) - (p.κ * (p.μ - 2)) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2 := by
      rw [show p.f = cylindricalQuad from rfl, show p.κ = 1 from rfl, show p.μ = 3 from rfl,
        ihC, ihx, hg_eq]
      let a : ℝ := (1 - 1 / c₀) ^ k * a₀
      have hcand : a • e₀ + xBar - (1 / c₀) • (a • e₀) = ((1 - 1 / c₀) * a) • e₀ + xBar := by
        rw [smul_smul]; module
      have hnorm_g : ‖a • e₀‖ ^ 2 = a ^ 2 := by
        have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
        rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
      rw [hcand, hnorm_g, cylindricalQuad, cylindricalQuad]
      have hx1 : (((1 - 1 / c₀) * a) • e₀ + xBar) 0 = (1 - 1 / c₀) * a := by simp [e₀, hxBar_0]
      have hx2 : (a • e₀ + xBar) 0 = a := by simp [e₀, hxBar_0]
      rw [hx1, hx2]
      have hdiff_eq : (1 / 2 : ℝ) * ((1 - 1 / c₀) * a) ^ 2 -
          ((1 / 2 : ℝ) * a ^ 2 - (1 * (3 - 2)) / (2 * c₀ * 3) * a ^ 2) =
          (3 - 5 * c₀) / (6 * c₀ ^ 2) * a ^ 2 := by field_simp [hc₀_pos.ne']; ring
      have hle0 : (3 - 5 * c₀) / (6 * c₀ ^ 2) * a ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _)
      linarith
    have hu := (run.hupdate k).1 hsuff
    refine ⟨?_, hu.2.trans ihC⟩
    rw [hu.1, ihx, ihC, hg_eq, show p.κ = 1 from rfl, pow_succ, mul_assoc, smul_smul]
    module

/-- For any `ξ > 0, C > 0, Δ > 0`, `cylindricalQuad_dfcParams ξ C hΔ` satisfies every
local and global DFC assumption (including `∀ k, ∇ cylindricalQuad ((dfcRun p).x k) ≠ 0` and
`MapClusterPt xBar atTop (dfcRun p).x`), and global DFC KL convergence and rates yield
convergence to `xBar` with R-linear convergence of iterates, gradients, and values. -/
theorem cylindricalQuad_dfc_witness {ξ C Δ : ℝ} (hξ : 0 < ξ) (hC : 0 < C) (hΔ : 0 < Δ) :
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    let p := cylindricalQuad_dfcParams ξ C hΔ
    let run := dfcRun p
    p.x₀ ∈ Metric.ball xBar ξ ∧
    p.δ₀ ∈ Set.Ioc 0 Δ ∧
    C ∈ Set.Ioc 0 p.C₀ ∧
    (∀ k, ∇ cylindricalQuad (run.x k) ≠ 0) ∧
    MapClusterPt xBar Filter.atTop run.x ∧
    Filter.Tendsto run.x Filter.atTop (𝓝 xBar) ∧
    Optimization.ConvergesRLinearlyTo run.x xBar ∧
    Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ cylindricalQuad (run.x k)) 0 ∧
    Optimization.ConvergesRLinearlyTo (fun k ↦ cylindricalQuad (run.x k))
      (cylindricalQuad xBar) := by
  intro xBar p run
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  let c₀ : ℝ := max C 2
  let a₀ : ℝ := min (ξ / 2) 1
  have hc₀_ge : 2 ≤ c₀ := le_max_right C 2
  have ha₀_pos : 0 < a₀ := lt_min (half_pos hξ) zero_lt_one
  have h1c₀_pos : 0 < 1 - 1 / c₀ := by
    have : 1 / c₀ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hc₀_ge
    linarith
  have h1c₀_lt : 1 - 1 / c₀ < 1 := by
    have hc₀_pos : 0 < c₀ := by linarith
    have : 0 < 1 / c₀ := one_div_pos.mpr hc₀_pos
    linarith
  have hclosed := cylindricalQuad_dfcRun_closed_form ξ C hΔ
  have hx₀ : p.x₀ ∈ Metric.ball xBar ξ := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖a₀ • e₀ + xBar - xBar‖ < ξ
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ha₀_pos.le, he₀_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hξ)
  have hδ₀ : p.δ₀ ∈ Set.Ioc 0 Δ := ⟨lt_min hΔ zero_lt_one, min_le_left Δ 1⟩
  have hC₀ : C ∈ Set.Ioc 0 p.C₀ := ⟨hC, le_max_left C 2⟩
  have hgrad : ∀ k, ∇ cylindricalQuad (run.x k) ≠ 0 := fun k ↦ by
    rw [cylindricalQuad_gradient, (hclosed k).1]
    have hx_0 : (((1 - 1 / c₀) ^ k * a₀) • e₀ + xBar) 0 = (1 - 1 / c₀) ^ k * a₀ := by
      simp [e₀, xBar]
    rw [hx_0, smul_ne_zero_iff]
    exact ⟨(mul_pos (pow_pos h1c₀_pos k) ha₀_pos).ne', he₀_ne⟩
  have hlim_direct : Filter.Tendsto run.x Filter.atTop (𝓝 xBar) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 - 1 / c₀) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1c₀_pos.le h1c₀_lt
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((1 - 1 / c₀) ^ k * a₀) • e₀ + xBar)
        Filter.atTop (𝓝 ((0 * a₀) • e₀ + xBar)) :=
      ((hpow.mul_const a₀).smul tendsto_const_nhds).add tendsto_const_nhds
    simp only [zero_mul, zero_smul, zero_add] at h1
    exact h1.congr fun k ↦ ((hclosed k).1).symm
  have hacc : MapClusterPt xBar Filter.atTop run.x := hlim_direct.mapClusterPt
  have hkl_prop : HasKLPropertyAt p.f xBar := cylindricalQuad_hasKLExponentAt.hasKLPropertyAt
  have hkl_exp : HasKLExponentAt p.f xBar 1 (1 / 2) := cylindricalQuad_hasKLExponentAt
  have hkl_tend := run.tendsto_of_kl hgrad hacc hkl_prop
  have hkl_rates := run.rates_of_kl_exponent hgrad hacc hkl_exp
  have hlin := hkl_rates.2.1 ⟨by norm_num, le_rfl⟩
  exact ⟨hx₀, hδ₀, hC₀, hgrad, hacc, hkl_tend, hlin.1, hlin.2.1, hlin.2.2⟩

/-- Joint intended-domain witness showing simultaneous non-vacuity of local DFC convergence and
rates (`dfc_local_convergence`, `dfc_local_rates_of_kl_exponent`) and global DFC KL convergence
and rates (`DFCRun.tendsto_of_kl`, `DFCRun.rates_of_kl_exponent`) on `cylindricalQuad` with
nonisolated local minimizer `xBar := 3 • single 1 1`. -/
theorem cylindricalQuad_dfc_joint_witness {Δ : ℝ} (hΔ : 0 < Δ) :
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    ∃ ξ > 0, ∃ C > 0, ∃ p : DFCParams 2,
      p.f = cylindricalQuad ∧
      p.G = centralFiniteDiff cylindricalQuad ∧
      p.θ = 1 / 2 ∧
      p.μ = 3 ∧
      p.r = 2 ∧
      p.κ = 1 ∧
      p.x₀ ∈ Metric.ball xBar ξ ∧
      p.δ₀ ∈ Set.Ioc 0 Δ ∧
      C ≤ p.C₀ ∧
      (∀ k, ∇ cylindricalQuad ((dfcRun p).x k) ≠ 0) ∧
      MapClusterPt xBar Filter.atTop (dfcRun p).x ∧
      Filter.Tendsto (dfcRun p).x Filter.atTop (𝓝 xBar) ∧
      IsLocalMin cylindricalQuad xBar ∧
      Optimization.ConvergesRLinearlyTo (dfcRun p).x xBar ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ cylindricalQuad ((dfcRun p).x k)) 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ cylindricalQuad ((dfcRun p).x k))
        (cylindricalQuad xBar) := by
  intro xBar
  have hG := isGlobalGradApprox_centralFiniteDiff cylindricalQuad_isC11With
  have hmin := cylindricalQuad_nonisolated_isLocalMin.1
  have hkl_exp := cylindricalQuad_hasKLExponentAt
  obtain ⟨ξ₁, hξ₁, C₁, hC₁, hloc1⟩ :=
    dfc_local_convergence cylindricalQuad_isC11With hG hΔ (θ := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩ (by norm_num : (2 : ℝ) < 3) zero_lt_one hmin
      hkl_exp.hasKLPropertyAt
  obtain ⟨ξ₂, hξ₂, C₂, hC₂, hloc2⟩ :=
    dfc_local_rates_of_kl_exponent cylindricalQuad_isC11With hG hΔ (θ := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩ (by norm_num : (2 : ℝ) < 3) zero_lt_one hmin hkl_exp
  let ξ : ℝ := min ξ₁ ξ₂
  let C : ℝ := max C₁ C₂
  have hξ : 0 < ξ := lt_min hξ₁ hξ₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  let p := cylindricalQuad_dfcParams ξ C hΔ
  let run := dfcRun p
  obtain ⟨hx₀, hδ₀, hC₀, hgrad, hacc, _, _, _, _⟩ := cylindricalQuad_dfc_witness hξ hC hΔ
  obtain ⟨xTilde1, hxTilde1_lim, _, _⟩ :=
    hloc1 p run rfl rfl rfl rfl rfl (Metric.ball_subset_ball (min_le_left _ _) hx₀) hδ₀
      ((le_max_left C₁ C₂).trans hC₀.2) hgrad
  obtain ⟨xTilde2, hxTilde2_lim, hmin2, _, hlin2, _⟩ :=
    hloc2 p run rfl rfl rfl rfl rfl (Metric.ball_subset_ball (min_le_right _ _) hx₀) hδ₀
      ((le_max_right C₁ C₂).trans hC₀.2) hgrad
  have hkl_p : HasKLExponentAt p.f xBar 1 (1 / 2) := hkl_exp
  have hglobal_lim := run.tendsto_of_kl hgrad hacc hkl_p.hasKLPropertyAt
  have hglobal_rates := run.rates_of_kl_exponent hgrad hacc hkl_p
  have hxTilde2_eq : xTilde2 = xBar := tendsto_nhds_unique hxTilde2_lim hglobal_lim
  have hlin_loc := hlin2 ⟨by norm_num, le_rfl⟩
  have hlin_glob := hglobal_rates.2.1 ⟨by norm_num, le_rfl⟩
  rw [hxTilde2_eq] at hlin_loc hmin2
  refine ⟨ξ, hξ, C, hC, p, rfl, rfl, rfl, rfl, rfl, rfl, hx₀, hδ₀, hC₀.2, hgrad, hacc,
    hglobal_lim, hmin2, hlin_glob.1, hlin_loc.2.1, hlin_loc.2.2⟩

/-! #### 4b. Local DFB + GDF joint witness on `cylindricalQuad` -/

/-- Explicit `DFBParams 2` configuration on `cylindricalQuad` with `centralFiniteDiff`,
`τBar := min T (1 / 2)`, `tMin₀ := τBar / 2`, `C₀ := max C 1`, `β := 1 / 4`, `γ := 1 / 2`, and
`ν k := (1 / 2) ^ (k + 1)`. -/
noncomputable def cylindricalQuad_dfbParams (ξ C : ℝ) {T Δ : ℝ}
    (hT : 0 < T) (hΔ : 0 < Δ) : DFBParams 2 where
  f := cylindricalQuad
  hf := cylindricalQuad_isC11With.isC11
  G := centralFiniteDiff cylindricalQuad
  hG := (isGlobalGradApprox_centralFiniteDiff cylindricalQuad_isC11With).isLocalGradApprox
  x₀ := min (ξ / 2) 1 • EuclideanSpace.single 0 (1 : ℝ) +
    (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  δ₀ := min Δ 1
  hδ₀ := lt_min hΔ zero_lt_one
  C₀ := max C 1
  hC₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  θ := 1 / 2
  hθ := ⟨by norm_num, by norm_num⟩
  μ := 3
  hμ := by norm_num
  η := 2
  hη := by norm_num
  β := 1 / 4
  hβ := ⟨by norm_num, by norm_num⟩
  γ := 1 / 2
  hγ := ⟨by norm_num, by norm_num⟩
  τBar := min T (1 / 2)
  hτBar := lt_min hT (by norm_num)
  tMin₀ := min T (1 / 2) / 2
  htMin₀ := ⟨half_pos (lt_min hT (by norm_num)), half_lt_self (lt_min hT (by norm_num))⟩
  ν k := (1 / 2 : ℝ) ^ (k + 1)
  hν_nn k := by positivity
  hν_lim := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, zero_mul] using hpow.mul_const (1 / 2 : ℝ)

/-- Explicit `GDFParams 2` configuration matching `cylindricalQuad_dfbParams` with constant
stepsize `τ k := min T (1 / 2)` and threshold `C k := max C 1`. -/
noncomputable def cylindricalQuad_gdfParams (ξ C : ℝ) {T Δ : ℝ}
    (hT : 0 < T) (hΔ : 0 < Δ) : GDFParams 2 where
  f := cylindricalQuad
  hf := cylindricalQuad_isC11With.1
  G := centralFiniteDiff cylindricalQuad
  hG := (isGlobalGradApprox_centralFiniteDiff cylindricalQuad_isC11With).isLocalGradApprox
  x₀ := min (ξ / 2) 1 • EuclideanSpace.single 0 (1 : ℝ) +
    (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  δ₀ := min Δ 1
  hδ₀ := lt_min hΔ zero_lt_one
  C _ := max C 1
  hC_pos _ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  θ := 1 / 2
  hθ := ⟨by norm_num, by norm_num⟩
  μ := 3
  hμ := by norm_num
  ν k := (1 / 2 : ℝ) ^ (k + 1)
  hν_pos k := by positivity
  τ _ := min T (1 / 2)
  hτ_nn _ := (lt_min hT (by norm_num)).le

private lemma cylindricalQuad_dfb_step {T : ℝ} (p : DFBParams 2) (run : DFBRun p)
    (hf : p.f = cylindricalQuad) (hG : p.G = centralFiniteDiff cylindricalQuad)
    (hβ : p.β = 1 / 4) (hτBar : p.τBar = min T (1 / 2))
    (hT_pos : 0 < min T (1 / 2)) (hT_le : min T (1 / 2) ≤ 1 / 2)
    (hν_pos : ∀ k, 0 < p.ν k) {m : ℕ} {a : ℝ}
    (hxm : run.x m = a • EuclideanSpace.single 0 (1 : ℝ) +
      (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))
    (htMin : run.tMin m = min T (1 / 2) / 2) :
    run.g m = a • EuclideanSpace.single 0 (1 : ℝ) ∧ run.τ m = min T (1 / 2) ∧
      run.tMin (m + 1) = min T (1 / 2) / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  let τ₀ : ℝ := min T (1 / 2)
  have hxBar_0 : xBar 0 = 0 := by simp [xBar]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have hmin_pos : 0 < min (run.δ (m + 1)) (p.ν m) := lt_min (run.hδ_pos (m + 1)) (hν_pos m)
  have hg_eq : run.g m = a • e₀ := by
    rw [run.hg_eq m, hG, centralFiniteDiff_cylindricalQuad_eq_gradient (run.x m) hmin_pos,
      cylindricalQuad_gradient, hxm]
    simp [e₀]
  have harm0 : p.f (run.x m - τ₀ • run.g m) ≤ p.f (run.x m) - p.β * τ₀ * ‖run.g m‖ ^ 2 := by
    rw [hf, hβ, hxm, hg_eq]
    have hcand : a • e₀ + xBar - τ₀ • (a • e₀) = ((1 - τ₀) * a) • e₀ + xBar := by
      rw [smul_smul]; module
    have hnorm_g : ‖a • e₀‖ ^ 2 = a ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
    rw [hcand, hnorm_g, cylindricalQuad, cylindricalQuad]
    have hx1 : (((1 - τ₀) * a) • e₀ + xBar) 0 = (1 - τ₀) * a := by simp [e₀, hxBar_0]
    have hx2 : (a • e₀ + xBar) 0 = a := by simp [e₀, hxBar_0]
    rw [hx1, hx2]
    have hdiff_eq : (1 / 2 : ℝ) * ((1 - τ₀) * a) ^ 2 -
        ((1 / 2 : ℝ) * a ^ 2 - (1 / 4 : ℝ) * τ₀ * a ^ 2) =
        (τ₀ * (2 * τ₀ - 3) / 4) * a ^ 2 := by ring
    have hnonpos : τ₀ * (2 * τ₀ - 3) / 4 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hT_pos.le (by linarith))
        (by norm_num)
    nlinarith [sq_nonneg a]
  have hidx0 : run.backtrackIdx m = 0 := by
    by_contra hne
    have hfail := ((run.ht_spec m).2 0 (Nat.pos_of_ne_zero hne)).1
    rw [pow_zero, mul_one, hτBar] at hfail
    linarith
  have ht_eq : run.t m = τ₀ := by rw [run.ht_eq m, hidx0, pow_zero, mul_one, hτBar]
  have hge_min : run.tMin m ≤ run.t m := by rw [htMin, ht_eq]; linarith
  have hu := (run.hupdate m).1 hge_min
  exact ⟨hg_eq, hu.1.trans ht_eq, hu.2.2.trans htMin⟩

private lemma cylindricalQuad_dfbRun_closed_form (ξ C : ℝ) {T Δ : ℝ}
    (hT : 0 < T) (hΔ : 0 < Δ) :
    let p := cylindricalQuad_dfbParams ξ C hT hΔ
    let run := dfbRun p
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    let τ₀ : ℝ := min T (1 / 2)
    let a₀ : ℝ := min (ξ / 2) 1
    ∀ k : ℕ,
      run.x k = ((1 - τ₀) ^ k * a₀) • e₀ + xBar ∧ run.tMin k = τ₀ / 2 ∧ run.τ k = τ₀ := by
  intro p run e₀ xBar τ₀ a₀ k
  have hτ₀_pos : 0 < τ₀ := lt_min hT (by norm_num)
  have hτ₀_le : τ₀ ≤ 1 / 2 := min_le_right T (1 / 2)
  have hν_pos : ∀ m, 0 < p.ν m := fun m ↦ by dsimp [p, cylindricalQuad_dfbParams]; positivity
  suffices h : ∀ m : ℕ, run.x m = ((1 - τ₀) ^ m * a₀) • e₀ + xBar ∧ run.tMin m = τ₀ / 2 by
    have hs := cylindricalQuad_dfb_step p run rfl rfl rfl rfl hτ₀_pos hτ₀_le hν_pos (h k).1 (h k).2
    exact ⟨(h k).1, (h k).2, hs.2.1⟩
  intro m
  induction m with
  | zero => simp [run.hx₀, run.htMin₀, p, cylindricalQuad_dfbParams, a₀, τ₀, e₀, xBar]
  | succ m ih =>
    have hs := cylindricalQuad_dfb_step p run rfl rfl rfl rfl hτ₀_pos hτ₀_le hν_pos ih.1 ih.2
    refine ⟨?_, hs.2.2⟩
    rw [run.hx_succ m, hs.1, hs.2.1, ih.1, pow_succ, mul_assoc, smul_smul]
    module

private lemma cylindricalQuad_gdfRun_closed_form (ξ C : ℝ) {T Δ : ℝ}
    (hT : 0 < T) (hΔ : 0 < Δ) :
    let p := cylindricalQuad_gdfParams ξ C hT hΔ
    let run := gdfRun p
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    let τ₀ : ℝ := min T (1 / 2)
    let a₀ : ℝ := min (ξ / 2) 1
    ∀ k : ℕ, run.x k = ((1 - τ₀) ^ k * a₀) • e₀ + xBar := by
  intro p run e₀ xBar τ₀ a₀ k
  have hxBar_0 : xBar 0 = 0 := by simp [xBar]
  induction k with
  | zero => simp [run.hx₀, p, cylindricalQuad_gdfParams, a₀, e₀, xBar]
  | succ k ih =>
    have hmin_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos (k + 1)) (p.hν_pos k)
    have hg_eq : run.g k = ((1 - τ₀) ^ k * a₀) • e₀ := by
      rw [run.hg_eq k]
      change centralFiniteDiff cylindricalQuad (run.x k) (min (run.δ (k + 1)) (p.ν k)) = _
      rw [centralFiniteDiff_cylindricalQuad_eq_gradient (run.x k) hmin_pos,
        cylindricalQuad_gradient, ih]
      simp [e₀, hxBar_0]
    rw [run.hx_succ k, ih, hg_eq, show p.τ k = τ₀ from rfl, pow_succ, mul_assoc, smul_smul]
    module

/-- For any `ξ > 0, T > 0, C > 0, Δ > 0`, `cylindricalQuad_dfbParams` and
`cylindricalQuad_gdfParams` share the same trajectory converging to `xBar := 3 • single 1 1`,
inhabit `∀ k, ∇ cylindricalQuad (x k) ≠ 0`, `Bornology.IsBounded (Set.range x)`, and
`¬ Summable pGDF.τ`, and satisfy global DFB convergence and KL rate theorems. -/
theorem cylindricalQuad_dfb_gdf_witness {ξ T C Δ : ℝ}
    (hξ : 0 < ξ) (hT : 0 < T) (hC : 0 < C) (hΔ : 0 < Δ) :
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    let pDFB := cylindricalQuad_dfbParams ξ C hT hΔ
    let pGDF := cylindricalQuad_gdfParams ξ C hT hΔ
    let runDFB := dfbRun pDFB
    let runGDF := gdfRun pGDF
    (∀ k, runDFB.x k = runGDF.x k) ∧
    pDFB.x₀ ∈ Metric.ball xBar ξ ∧
    pDFB.δ₀ ∈ Set.Ioc 0 Δ ∧
    pDFB.τBar ∈ Set.Ioc 0 T ∧
    C ∈ Set.Ioc 0 pDFB.C₀ ∧
    (∀ k, 0 < pDFB.ν k) ∧
    (∀ k, pGDF.τ k ∈ Set.Icc 0 T) ∧
    (∀ k, C ≤ pGDF.C k) ∧
    ¬ Summable pGDF.τ ∧
    (∃ τ₀ > 0, ∀ᶠ k in Filter.atTop, τ₀ ≤ pGDF.τ k) ∧
    (∀ k, ∇ cylindricalQuad (runDFB.x k) ≠ 0) ∧
    Bornology.IsBounded (Set.range runDFB.x) ∧
    MapClusterPt xBar Filter.atTop runDFB.x ∧
    Filter.Tendsto runDFB.x Filter.atTop (𝓝 xBar) ∧
    Optimization.ConvergesRLinearlyTo runDFB.x xBar ∧
    Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ cylindricalQuad (runDFB.x k)) 0 ∧
    Optimization.ConvergesRLinearlyTo (fun k ↦ cylindricalQuad (runDFB.x k))
      (cylindricalQuad xBar) := by
  intro xBar pDFB pGDF runDFB runGDF
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  let τ₀ : ℝ := min T (1 / 2)
  let a₀ : ℝ := min (ξ / 2) 1
  have hτ₀_pos : 0 < τ₀ := lt_min hT (by norm_num)
  have hτ₀_le : τ₀ ≤ 1 / 2 := min_le_right T (1 / 2)
  have h1τ₀_pos : 0 < 1 - τ₀ := by linarith
  have h1τ₀_lt : 1 - τ₀ < 1 := by linarith
  have ha₀_pos : 0 < a₀ := lt_min (half_pos hξ) zero_lt_one
  have hdfb := cylindricalQuad_dfbRun_closed_form ξ C hT hΔ
  have hgdf := cylindricalQuad_gdfRun_closed_form ξ C hT hΔ
  have hx_eq : ∀ k, runDFB.x k = runGDF.x k := fun k ↦ (hdfb k).1.trans (hgdf k).symm
  have hx₀ : pDFB.x₀ ∈ Metric.ball xBar ξ := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖a₀ • e₀ + xBar - xBar‖ < ξ
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ha₀_pos.le, he₀_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hξ)
  have hδ₀ : pDFB.δ₀ ∈ Set.Ioc 0 Δ := ⟨lt_min hΔ zero_lt_one, min_le_left Δ 1⟩
  have hτBar : pDFB.τBar ∈ Set.Ioc 0 T := ⟨hτ₀_pos, min_le_left T (1 / 2)⟩
  have hC₀ : C ∈ Set.Ioc 0 pDFB.C₀ := ⟨hC, le_max_left C 1⟩
  have hν_pos : ∀ k, 0 < pDFB.ν k := fun k ↦ by dsimp [pDFB, cylindricalQuad_dfbParams]; positivity
  have hτ_mem : ∀ k, pGDF.τ k ∈ Set.Icc 0 T := fun _ ↦ ⟨hτ₀_pos.le, min_le_left T (1 / 2)⟩
  have hC_mem : ∀ k, C ≤ pGDF.C k := fun _ ↦ le_max_left C 1
  have hnsum : ¬ Summable pGDF.τ := fun hsum ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero (Iio_mem_nhds hτ₀_pos))
    exact absurd (hK K le_rfl) (not_lt.mpr le_rfl)
  have hτ_low : ∃ τMin > 0, ∀ᶠ k in Filter.atTop, τMin ≤ pGDF.τ k :=
    ⟨τ₀, hτ₀_pos, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
  have hgrad : ∀ k, ∇ cylindricalQuad (runDFB.x k) ≠ 0 := fun k ↦ by
    rw [cylindricalQuad_gradient, (hdfb k).1]
    have hx_0 : (((1 - τ₀) ^ k * a₀) • e₀ + xBar) 0 = (1 - τ₀) ^ k * a₀ := by simp [e₀, xBar]
    rw [hx_0, smul_ne_zero_iff]
    exact ⟨(mul_pos (pow_pos h1τ₀_pos k) ha₀_pos).ne', he₀_ne⟩
  have hbdd : Bornology.IsBounded (Set.range runDFB.x) := by
    refine (Metric.isBounded_closedBall (x := xBar) (r := 1)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, (hdfb k).1, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg h1τ₀_pos.le k) ha₀_pos.le), he₀_norm, mul_one]
    calc (1 - τ₀) ^ k * a₀ ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ h1τ₀_pos.le h1τ₀_lt.le) (min_le_right _ _) ha₀_pos.le zero_le_one
      _ = 1 := one_mul 1
  have hlim_direct : Filter.Tendsto runDFB.x Filter.atTop (𝓝 xBar) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 - τ₀) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1τ₀_pos.le h1τ₀_lt
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((1 - τ₀) ^ k * a₀) • e₀ + xBar)
        Filter.atTop (𝓝 ((0 * a₀) • e₀ + xBar)) :=
      ((hpow.mul_const a₀).smul tendsto_const_nhds).add tendsto_const_nhds
    simp only [zero_mul, zero_smul, zero_add] at h1
    exact h1.congr fun k ↦ ((hdfb k).1).symm
  have hacc : MapClusterPt xBar Filter.atTop runDFB.x := hlim_direct.mapClusterPt
  have hkl_prop : HasKLPropertyAt pDFB.f xBar := cylindricalQuad_hasKLExponentAt.hasKLPropertyAt
  have hkl_exp : HasKLExponentAt pDFB.f xBar 1 (1 / 2) := cylindricalQuad_hasKLExponentAt
  have hkl_tend := runDFB.tendsto_of_kl_of_bounded hgrad hν_pos hbdd hacc hkl_prop
  have hkl_rates := runDFB.rates_of_kl_exponent_of_bounded hgrad hν_pos hbdd hacc hkl_exp
  have hlin := hkl_rates.2.1 ⟨by norm_num, le_rfl⟩
  exact ⟨hx_eq, hx₀, hδ₀, hτBar, hC₀, hν_pos, hτ_mem, hC_mem, hnsum, hτ_low, hgrad, hbdd,
    hacc, hkl_tend, hlin.1, hlin.2.1, hlin.2.2⟩

/-- Joint intended-domain witness showing simultaneous non-vacuity of local GDF convergence and
rates (`gdf_local_convergence`, `gdf_local_rates_of_kl_exponent`), local DFB convergence and rates
(`dfb_local_convergence`, `dfb_local_rates_of_kl_exponent`), and global DFB KL convergence and
rates (`DFBRun.tendsto_of_kl_of_bounded`, `DFBRun.rates_of_kl_exponent_of_bounded`) on
`cylindricalQuad` with nonisolated local minimizer `xBar := 3 • single 1 1`. -/
theorem cylindricalQuad_dfb_gdf_joint_witness {Δ : ℝ} (hΔ : 0 < Δ) :
    let xBar : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
    ∃ ξ > 0, ∃ T > 0, ∃ C > 0, ∃ (pDFB : DFBParams 2) (pGDF : GDFParams 2),
      pDFB.f = cylindricalQuad ∧
      pDFB.G = centralFiniteDiff cylindricalQuad ∧
      pGDF.f = cylindricalQuad ∧
      pGDF.G = centralFiniteDiff cylindricalQuad ∧
      (∀ k, (dfbRun pDFB).x k = (gdfRun pGDF).x k) ∧
      pDFB.x₀ ∈ Metric.ball xBar ξ ∧
      pDFB.δ₀ ∈ Set.Ioc 0 Δ ∧
      pDFB.τBar ∈ Set.Ioc 0 T ∧
      C ≤ pDFB.C₀ ∧
      (∀ k, 0 < pDFB.ν k) ∧
      (∀ k, pGDF.τ k ∈ Set.Icc 0 T) ∧
      (∀ k, C ≤ pGDF.C k) ∧
      ¬ Summable pGDF.τ ∧
      (∀ k, ∇ cylindricalQuad ((dfbRun pDFB).x k) ≠ 0) ∧
      Bornology.IsBounded (Set.range (dfbRun pDFB).x) ∧
      Filter.Tendsto (dfbRun pDFB).x Filter.atTop (𝓝 xBar) ∧
      IsLocalMin cylindricalQuad xBar ∧
      Optimization.ConvergesRLinearlyTo (dfbRun pDFB).x xBar ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ cylindricalQuad ((dfbRun pDFB).x k)) 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ cylindricalQuad ((dfbRun pDFB).x k))
        (cylindricalQuad xBar) := by
  intro xBar
  have hG_loc :=
    (isGlobalGradApprox_centralFiniteDiff cylindricalQuad_isC11With).isLocalGradApprox
  have hmin := cylindricalQuad_nonisolated_isLocalMin.1
  have hkl_exp := cylindricalQuad_hasKLExponentAt
  have hlocLip : ∃ U ∈ 𝓝 xBar, ∃ L > 0,
      ∀ u ∈ U, ∀ v ∈ U, ‖∇ cylindricalQuad u - ∇ cylindricalQuad v‖ ≤ L * ‖u - v‖ :=
    ⟨Set.univ, Filter.univ_mem, 1, zero_lt_one,
      fun u _ v _ ↦ cylindricalQuad_isC11With.2.2 u v⟩
  obtain ⟨ξ₁, hξ₁, T₁, hT₁, C₁, hC₁, hgdf_conv⟩ :=
    gdf_local_convergence cylindricalQuad_isC11With.1 hG_loc hΔ (θ := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩ (by norm_num : (2 : ℝ) < 3) hmin hkl_exp.hasKLPropertyAt
      hlocLip
  obtain ⟨ξ₂, hξ₂, T₂, hT₂, C₂, hC₂, hgdf_rates⟩ :=
    gdf_local_rates_of_kl_exponent cylindricalQuad_isC11With.1 hG_loc hΔ (θ := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩ (by norm_num : (2 : ℝ) < 3) hmin hkl_exp hlocLip
  obtain ⟨ξ₃, hξ₃, T₃, hT₃, C₃, hC₃, hdf_conv⟩ :=
    dfb_local_convergence cylindricalQuad_isC11With.isC11 hG_loc hΔ (θ := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩ (by norm_num : (2 : ℝ) < 3) hmin hkl_exp.hasKLPropertyAt
  obtain ⟨ξ₄, hξ₄, T₄, hT₄, C₄, hC₄, hdf_rates⟩ :=
    dfb_local_rates_of_kl_exponent cylindricalQuad_isC11With.isC11 hG_loc hΔ (θ := (1 / 2 : ℝ))
      ⟨by norm_num, by norm_num⟩ (by norm_num : (2 : ℝ) < 3) hmin hkl_exp
  let ξ : ℝ := min (min ξ₁ ξ₂) (min ξ₃ ξ₄)
  let T : ℝ := min (min T₁ T₂) (min T₃ T₄)
  let C : ℝ := max (max C₁ C₂) (max C₃ C₄)
  have hξ : 0 < ξ := lt_min (lt_min hξ₁ hξ₂) (lt_min hξ₃ hξ₄)
  have hT : 0 < T := lt_min (lt_min hT₁ hT₂) (lt_min hT₃ hT₄)
  have hC : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hC₁ (le_max_left _ _)) (le_max_left _ _)
  let pDFB := cylindricalQuad_dfbParams ξ C hT hΔ
  let pGDF := cylindricalQuad_gdfParams ξ C hT hΔ
  let runDFB := dfbRun pDFB
  let runGDF := gdfRun pGDF
  obtain ⟨hx_eq, hx₀, hδ₀, hτBar, hC₀, hν_pos, hτ_mem, hC_mem, hnsum, hτ_low, hgrad, hbdd,
    hacc, _, _, _, _⟩ := cylindricalQuad_dfb_gdf_witness hξ hT hC hΔ
  have hx₀_GDF : pGDF.x₀ ∈ Metric.ball xBar ξ := hx₀
  have hgrad_GDF : ∀ k, ∇ cylindricalQuad (runGDF.x k) ≠ 0 := fun k ↦ by
    rw [← hx_eq k]; exact hgrad k
  have hξ_le₁ : ξ ≤ ξ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hξ_le₂ : ξ ≤ ξ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hξ_le₃ : ξ ≤ ξ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hξ_le₄ : ξ ≤ ξ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hx₀₁ : pGDF.x₀ ∈ Metric.ball xBar ξ₁ := Metric.ball_subset_ball hξ_le₁ hx₀_GDF
  have hx₀₂ : pGDF.x₀ ∈ Metric.ball xBar ξ₂ := Metric.ball_subset_ball hξ_le₂ hx₀_GDF
  have hx₀₃ : pDFB.x₀ ∈ Metric.ball xBar ξ₃ := Metric.ball_subset_ball hξ_le₃ hx₀
  have hx₀₄ : pDFB.x₀ ∈ Metric.ball xBar ξ₄ := Metric.ball_subset_ball hξ_le₄ hx₀
  have hτ_1 : ∀ k, pGDF.τ k ∈ Set.Icc 0 T₁ := fun k ↦
    ⟨(hτ_mem k).1, (hτ_mem k).2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hτ_2 : ∀ k, pGDF.τ k ∈ Set.Icc 0 T₂ := fun k ↦
    ⟨(hτ_mem k).1, (hτ_mem k).2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hτBar_3 : pDFB.τBar ∈ Set.Ioc 0 T₃ :=
    ⟨hτBar.1, hτBar.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hτBar_4 : pDFB.τBar ∈ Set.Ioc 0 T₄ :=
    ⟨hτBar.1, hτBar.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hC_1 : ∀ k, C₁ ≤ pGDF.C k := fun k ↦
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hC_mem k)
  have hC_2 : ∀ k, C₂ ≤ pGDF.C k := fun k ↦
    ((le_max_right _ _).trans (le_max_left _ _)).trans (hC_mem k)
  have hC_3 : C₃ ≤ pDFB.C₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hC₀.2
  have hC_4 : C₄ ≤ pDFB.C₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hC₀.2
  obtain ⟨xG1, hxG1_lim, _⟩ :=
    hgdf_conv pGDF runGDF rfl rfl rfl rfl hx₀₁ hδ₀ hτ_1 hC_1 hgrad_GDF
  obtain ⟨xG2, hxG2_lim, _, _, _, _⟩ :=
    hgdf_rates pGDF runGDF rfl rfl rfl rfl hx₀₂ hδ₀ hτ_2 hC_2 hgrad_GDF hτ_low
  obtain ⟨xD3, hxD3_lim, _, _⟩ :=
    hdf_conv pDFB runDFB rfl rfl rfl rfl hx₀₃ hδ₀ hτBar_3 hC_3 hν_pos hgrad
  obtain ⟨xD4, hxD4_lim, hmin_D4, _, hlin_D4, _⟩ :=
    hdf_rates pDFB runDFB rfl rfl rfl rfl hx₀₄ hδ₀ hτBar_4 hC_4 hν_pos hgrad
  have hkl_p : HasKLExponentAt pDFB.f xBar 1 (1 / 2) := hkl_exp
  have hglob_lim := runDFB.tendsto_of_kl_of_bounded hgrad hν_pos hbdd hacc hkl_p.hasKLPropertyAt
  have hglob_rates := runDFB.rates_of_kl_exponent_of_bounded hgrad hν_pos hbdd hacc hkl_p
  have hxD4_eq : xD4 = xBar := tendsto_nhds_unique hxD4_lim hglob_lim
  have hlin_loc := hlin_D4 ⟨by norm_num, le_rfl⟩
  have hlin_glob := hglob_rates.2.1 ⟨by norm_num, le_rfl⟩
  rw [hxD4_eq] at hlin_loc hmin_D4
  refine ⟨ξ, hξ, T, hT, C, hC, pDFB, pGDF, rfl, rfl, rfl, rfl, hx_eq, hx₀, hδ₀, hτBar, hC₀.2,
    hν_pos, hτ_mem, hC_mem, hnsum, hgrad, hbdd, hglob_lim, hmin_D4, hlin_glob.1, hlin_loc.2.1,
    hlin_loc.2.2⟩

/-! #### 4c. Non-globally-Lipschitz `C^{1,1}` quartic witness (`quarticNorm` on `Fin 1`) -/

private lemma quarticNorm_gradient_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) x = ‖x‖ ^ 2 • x := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hmul := (hsq.pow 2).const_mul (1 / 4 : ℝ)
  have heq_fn : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * (‖z‖ ^ 2) ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) := by ext z; ring
  have heq_du : (1 / 4 : ℝ) •
      (((2 : ℕ) • (‖x‖ ^ 2) ^ (2 - 1)) • ((2 : ℕ) • innerSL ℝ x)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (‖x‖ ^ 2 • x) := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  rw [heq_fn, heq_du] at hmul
  exact (hasFDerivAt_iff_hasGradientAt.mp hmul).gradient.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

/-- The non-globally-Lipschitz `C^{1,1}` quartic objective `z ↦ (1 / 4) * ‖z‖ ^ 4` on
`EuclideanSpace ℝ (Fin 1)` satisfies `HasKLExponentAt · 0 (2 ^ (3 / 2 : ℝ)) (3 / 4)` with
exponent `q = 3 / 4 ∈ (1 / 2, 1)`. -/
theorem quarticNorm_hasKLExponentAt_zero :
    HasKLExponentAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
      0 ((2 : ℝ) ^ (3 / 2 : ℝ)) (3 / 4) := by
  refine ⟨Real.rpow_pos_of_pos zero_lt_two _, ⟨by norm_num, by norm_num⟩,
    1, zero_lt_one, Set.univ, Filter.univ_mem, fun x _ _ _ ↦ ?_⟩
  dsimp only
  rw [quarticNorm_gradient_fin1, norm_zero, zero_pow (by norm_num : 4 ≠ 0), mul_zero, sub_zero,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _), show ‖x‖ ^ 2 * ‖x‖ = ‖x‖ ^ 3 by ring]
  refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
  have h1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 4 = (64 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have h2 : (((1 / 4 : ℝ) * ‖x‖ ^ 4) ^ (3 / 4 : ℝ)) ^ 4 = ((1 / 4 : ℝ) * ‖x‖ ^ 4) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [mul_pow, h1, h2]; ring_nf; rfl

private lemma norm_sq_fin1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ ^ 2 = (y 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]

private lemma centralFiniteDiff_quarticNorm_fin1 (x : EuclideanSpace ℝ (Fin 1))
    {δ : ℝ} (hδ : δ ≠ 0) :
    centralFiniteDiff (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) x δ 0 =
      (x 0) ^ 3 + (x 0) * δ ^ 2 := by
  rw [centralFiniteDiff_apply]
  have h4p : ‖x + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 4 = (x 0 + δ) ^ 4 := by
    calc ‖x + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 4
        = (‖x + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2) ^ 2 := by ring
      _ = ((x + δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ^ 2) ^ 2 := by
          rw [norm_sq_fin1]
      _ = (x 0 + δ) ^ 4 := by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h4m : ‖x - δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 4 = (x 0 - δ) ^ 4 := by
    calc ‖x - δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 4
        = (‖x - δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2) ^ 2 := by ring
      _ = ((x - δ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ^ 2) ^ 2 := by
          rw [norm_sq_fin1]
      _ = (x 0 - δ) ^ 4 := by simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h4p, h4m]; field_simp [hδ]; ring

/-- Explicit `DFBParams 1` configuration on `z ↦ (1 / 4) * ‖z‖ ^ 4` with `centralFiniteDiff`,
`x₀ := single 0 1`, `δ₀ := 1`, `C₀ := 1`, `τBar := 1 / 8`, `tMin₀ := 1 / 16`, `β := 1 / 4`,
`γ := 1 / 2`, `θ := 1 / 2`, `μ := 3`, `η := 2`, and `ν k := (1 / 2) ^ (k + 1)`. -/
noncomputable def quarticNorm_dfbParams : DFBParams 1 where
  f := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4
  hf := (quarticNorm_isC11_not_isC11With zero_lt_one).1
  G := centralFiniteDiff (fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
  hG := isLocalGradApprox_centralFiniteDiff (quarticNorm_isC11_not_isC11With zero_lt_one).1
  x₀ := EuclideanSpace.single 0 (1 : ℝ)
  δ₀ := 1
  hδ₀ := zero_lt_one
  C₀ := 1
  hC₀ := zero_lt_one
  θ := 1 / 2
  hθ := ⟨by norm_num, by norm_num⟩
  μ := 3
  hμ := by norm_num
  η := 2
  hη := by norm_num
  β := 1 / 4
  hβ := ⟨by norm_num, by norm_num⟩
  γ := 1 / 2
  hγ := ⟨by norm_num, by norm_num⟩
  τBar := 1 / 8
  hτBar := by norm_num
  tMin₀ := 1 / 16
  htMin₀ := ⟨by norm_num, by norm_num⟩
  ν k := (1 / 2 : ℝ) ^ (k + 1)
  hν_nn k := by positivity
  hν_lim := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, zero_mul] using hpow.mul_const (1 / 2 : ℝ)

/-- Joint intended-domain witness on `z ↦ (1 / 4) * ‖z‖ ^ 4` (`EuclideanSpace ℝ (Fin 1)`) using
`quarticNorm_dfbParams`: proves `∀ k, 0 < ((dfbRun p).x k) 0 ≤ 1`, hence
`∀ k, ∇ f ((dfbRun p).x k) ≠ 0` and `Bornology.IsBounded (Set.range (dfbRun p).x)`, obtains
`MapClusterPt 0 Filter.atTop (dfbRun p).x` from global DFB convergence
(`DFBRun.tendsto_atBot_or_cluster_stationary`), and deduces full convergence `(dfbRun p).x → 0`
together with the polynomial `O(k ^ (-1 / 2))` iterate/gradient rate and `O(k ^ (-1))` value
rate from `DFBRun.rates_of_kl_exponent_of_bounded`. -/
theorem quarticNorm_dfb_joint_witness :
    let p := quarticNorm_dfbParams
    let run := dfbRun p
    (∀ k, 0 < (run.x k) 0 ∧ (run.x k) 0 ≤ 1) ∧
    (∀ k, ∇ p.f (run.x k) ≠ 0) ∧
    Bornology.IsBounded (Set.range run.x) ∧
    MapClusterPt 0 Filter.atTop run.x ∧
    Filter.Tendsto run.x Filter.atTop (𝓝 0) ∧
    (fun k : ℕ ↦ ‖run.x k - 0‖) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (fun k : ℕ ↦ ‖∇ p.f (run.x k)‖) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (fun k : ℕ ↦ p.f (run.x k) - p.f 0) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ)) := by
  intro p run
  have hν_pos : ∀ k, 0 < p.ν k := fun k ↦ by dsimp [p, quarticNorm_dfbParams]; positivity
  have hx_bounds : ∀ k : ℕ, 0 < (run.x k) 0 ∧ (run.x k) 0 ≤ 1 ∧ run.δ k ≤ 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [run.hx₀, p, quarticNorm_dfbParams],
        by simp [run.hx₀, p, quarticNorm_dfbParams],
        by simp [run.hδ₀, p, quarticNorm_dfbParams]⟩
    | succ k ih =>
      rcases ih with ⟨hxk_pos, hxk_le, hδk_le⟩
      have hδ_next_le : run.δ (k + 1) ≤ 1 := by
        rw [run.hδ_succ k]
        exact (mul_le_of_le_one_left (run.hδ_pos k).le
          (pow_le_one₀ p.hθ.1.le p.hθ.2.le)).trans hδk_le
      have hδ'_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos (k + 1)) (hν_pos k)
      have hδ'_le : min (run.δ (k + 1)) (p.ν k) ≤ 1 := (min_le_left _ _).trans hδ_next_le
      have hg_eq : (run.g k) 0 =
          (run.x k 0) ^ 3 + (run.x k 0) * (min (run.δ (k + 1)) (p.ν k)) ^ 2 := by
        rw [run.hg_eq k]; exact centralFiniteDiff_quarticNorm_fin1 (run.x k) hδ'_pos.ne'
      have hg_pos : 0 < (run.g k) 0 := by rw [hg_eq]; positivity
      have hg_le : (run.g k) 0 ≤ 2 * (run.x k 0) := by
        rw [hg_eq]
        have h1 : (run.x k 0) ^ 3 ≤ run.x k 0 := by
          have hsq : (run.x k 0) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have h2 : (run.x k 0) * (min (run.δ (k + 1)) (p.ν k)) ^ 2 ≤ run.x k 0 := by
          have hsq : (min (run.δ (k + 1)) (p.ν k)) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        linarith
      have hτ_nn : 0 ≤ run.τ k := by
        by_cases ht : run.tMin k ≤ run.t k
        · rw [((run.hupdate k).1 ht).1]; exact (run.htMin_pos k).le.trans ht
        · push Not at ht; rw [((run.hupdate k).2 ht).1]
      have hτ_le : run.τ k ≤ 1 / 8 := by
        by_cases ht : run.tMin k ≤ run.t k
        · rw [((run.hupdate k).1 ht).1, run.ht_eq k]
          have hγp : p.γ ^ (run.backtrackIdx k) ≤ 1 := pow_le_one₀ p.hγ.1.le p.hγ.2.le
          rw [show p.τBar = 1 / 8 from rfl]
          nlinarith
        · push Not at ht; rw [((run.hupdate k).2 ht).1]; norm_num
      have hx_succ_0 : (run.x (k + 1)) 0 = (run.x k) 0 - run.τ k * (run.g k) 0 := by
        rw [run.hx_succ k, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hlow : (3 / 4 : ℝ) * (run.x k) 0 ≤ (run.x (k + 1)) 0 := by
        rw [hx_succ_0]
        linarith [mul_le_mul hτ_le hg_le hg_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      have hup : (run.x (k + 1)) 0 ≤ (run.x k) 0 := by
        rw [hx_succ_0]; linarith [mul_nonneg hτ_nn hg_pos.le]
      exact ⟨by linarith, hup.trans hxk_le, hδ_next_le⟩
  have hx0_bounds : ∀ k, 0 < (run.x k) 0 ∧ (run.x k) 0 ≤ 1 := fun k ↦
    ⟨(hx_bounds k).1, (hx_bounds k).2.1⟩
  have hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0 := fun k heq ↦ by
    have h0 : ‖∇ p.f (run.x k)‖ = 0 := by rw [heq, norm_zero]
    change ‖∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) (run.x k)‖ = 0 at h0
    rw [quarticNorm_gradient_fin1, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      norm_sq_fin1 (run.x k), show ‖run.x k‖ = (run.x k) 0 by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos (hx0_bounds k).1]] at h0
    have hpos : 0 < (run.x k 0) ^ 2 * (run.x k 0) :=
      mul_pos (sq_pos_of_pos (hx0_bounds k).1) (hx0_bounds k).1
    linarith
  have hbdd : Bornology.IsBounded (Set.range run.x) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, show ‖run.x k‖ = (run.x k) 0 by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos (hx0_bounds k).1]]
    exact (hx0_bounds k).2
  have hnot_bot : ¬ Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop Filter.atBot := by
    intro hbot
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atBot.mp hbot (-1)
    have hnn : 0 ≤ p.f (run.x K) := by
      change 0 ≤ (1 / 4 : ℝ) * ‖run.x K‖ ^ 4; positivity
    linarith [hK K le_rfl]
  have hacc : MapClusterPt 0 Filter.atTop run.x := by
    rcases run.tendsto_atBot_or_cluster_stationary hgrad hν_pos with hbot | ⟨hstat, hcl, _⟩
    · exact absurd hbot hnot_bot
    · obtain ⟨xBar, hxBar⟩ := (hcl hbdd).1
      have hgx : ∇ p.f xBar = 0 := hstat xBar hxBar
      have hxBar0 : xBar = 0 := by
        change ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) xBar = 0 at hgx
        rw [quarticNorm_gradient_fin1, smul_eq_zero] at hgx
        rcases hgx with hnorm | h0
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
        · exact h0
      rwa [hxBar0] at hxBar
  have hkl_exp : HasKLExponentAt p.f 0 ((2 : ℝ) ^ (3 / 2 : ℝ)) (3 / 4) :=
    quarticNorm_hasKLExponentAt_zero
  have hrates := run.rates_of_kl_exponent_of_bounded hgrad hν_pos hbdd hacc hkl_exp
  have hpoly := hrates.2.2 ⟨by norm_num, by norm_num⟩
  have hexp1 : -((1 - (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1)) = -(1 / 2 : ℝ) := by norm_num
  have hexp2 : -((2 - 2 * (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1)) = (-1 : ℝ) := by norm_num
  rw [hexp1, hexp2] at hpoly
  exact ⟨hx0_bounds, hgrad, hbdd, hacc, hrates.1, hpoly.1, hpoly.2.1, hpoly.2.2⟩

end NonVacuityWitnesses

end Papers.arxiv_2311_16850
