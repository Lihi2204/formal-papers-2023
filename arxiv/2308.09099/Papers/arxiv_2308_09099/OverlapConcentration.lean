module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099,
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.GaussianSmartPath
public import Papers.arxiv_2308_09099.Model
public import Papers.arxiv_2308_09099.Perturbation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Exponential Overlap Concentration and Moment Bounds for the MSK Model

Formalization of the exponential overlap concentration inequality of Dey–Wu
(`\cite{DW21a}*{Theorem 1.7}`, `\label{thm1}` in `arXiv:2308.09099`), the counterexample
documenting the missing nonnegativity hypothesis $0 \le \gamma$ in the paper's statement of
Theorem 1.7, and the resulting polynomial overlap moment bounds
$\mathbb{E}\langle ((\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s)^{2p} \rangle \le C N^{-p}$
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

section SpectralProfileAndQuadraticForm

/-- Spectral absolute value $\mathcal{V} = |\Lambda^{1/2} \Delta^2 \Lambda^{1/2}|$ defined via the
spectral decomposition of the real symmetric matrix $\Lambda^{1/2} \Delta^2 \Lambda^{1/2}$. -/
noncomputable def symmProfileAbs {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := by
  classical
  exact if hΔ2 : Δ2.IsSymm then
    let hM := symmProfile_isHermitian hΔ2 (lam := lam)
    Matrix.of fun s t ↦ ∑ j : Fin m,
      |hM.eigenvalues j| * (hM.eigenvectorBasis j).ofLp s * (hM.eigenvectorBasis j).ofLp t
  else 0

/-- Coordinate evaluation of `symmProfileAbs` when $\Delta^2$ is symmetric. -/
theorem symmProfileAbs_apply {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : Δ2.IsSymm) (lam : Fin m → ℝ) (s t : Fin m) :
    symmProfileAbs Δ2 lam s t =
      let hM := symmProfile_isHermitian hΔ2 (lam := lam)
      ∑ j : Fin m, |hM.eigenvalues j| * (hM.eigenvectorBasis j).ofLp s *
        (hM.eigenvectorBasis j).ofLp t := by
  classical simp [symmProfileAbs, hΔ2]

/-- `symmProfileAbs Δ2 lam` is symmetric. -/
theorem symmProfileAbs_isSymm {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    (symmProfileAbs Δ2 lam).IsSymm := by
  classical
  by_cases hΔ2 : Δ2.IsSymm
  · ext s t; simp only [Matrix.transpose_apply, symmProfileAbs_apply hΔ2]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · ext s t; simp [symmProfileAbs, hΔ2]

/-- Diagonal entries of `symmProfileAbs Δ2 lam` are nonnegative. -/
theorem symmProfileAbs_diag_nonneg {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (s : Fin m) :
    0 ≤ symmProfileAbs Δ2 lam s s := by
  classical
  by_cases hΔ2 : Δ2.IsSymm
  · rw [symmProfileAbs_apply hΔ2]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hsq : 0 ≤ ((symmProfile_isHermitian hΔ2 (lam := lam)).eigenvectorBasis j).ofLp s ^ 2 :=
      sq_nonneg _
    nlinarith [abs_nonneg ((symmProfile_isHermitian hΔ2 (lam := lam)).eigenvalues j)]
  · simp [symmProfileAbs, hΔ2]

/-- Overlap quadratic form
$\mathcal{P}(\mathbf{x}) := \mathbf{x}^\top \Lambda^{1/2} \mathcal{V} \Lambda^{1/2} \mathbf{x}$. -/
noncomputable def overlapQuadForm {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam x : Fin m → ℝ) : ℝ :=
  ∑ s : Fin m, ∑ t : Fin m,
    (Real.sqrt (lam s) * x s) * symmProfileAbs Δ2 lam s t * (Real.sqrt (lam t) * x t)

/-- Definitional unfolding of `overlapQuadForm`. -/
theorem overlapQuadForm_def {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam x : Fin m → ℝ) :
    overlapQuadForm Δ2 lam x =
      ∑ s : Fin m, ∑ t : Fin m,
        (Real.sqrt (lam s) * x s) * symmProfileAbs Δ2 lam s t * (Real.sqrt (lam t) * x t) := by
  dsimp only [overlapQuadForm]

/-- Spectral decomposition of `overlapQuadForm` along the eigenbasis of
$\Lambda^{1/2} \Delta^2 \Lambda^{1/2}$. -/
theorem overlapQuadForm_eq_sum_eigenvalues {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : Δ2.IsSymm) (lam x : Fin m → ℝ) :
    overlapQuadForm Δ2 lam x =
      let hM := symmProfile_isHermitian hΔ2 (lam := lam)
      ∑ j : Fin m, |hM.eigenvalues j| *
        (∑ s : Fin m, (hM.eigenvectorBasis j).ofLp s * (Real.sqrt (lam s) * x s)) ^ 2 := by
  let hM := symmProfile_isHermitian hΔ2 (lam := lam)
  rw [overlapQuadForm_def]
  simp_rw [symmProfileAbs_apply hΔ2]
  have hterm : ∀ s t : Fin m,
      (Real.sqrt (lam s) * x s) *
        (∑ j : Fin m, |hM.eigenvalues j| * (hM.eigenvectorBasis j).ofLp s *
          (hM.eigenvectorBasis j).ofLp t) * (Real.sqrt (lam t) * x t) =
      ∑ j : Fin m, |hM.eigenvalues j| *
        ((hM.eigenvectorBasis j).ofLp s * (Real.sqrt (lam s) * x s)) *
        ((hM.eigenvectorBasis j).ofLp t * (Real.sqrt (lam t) * x t)) := by
    intro s t; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  ring

/-- Nonnegativity of `overlapQuadForm Δ2 lam x` for all $\mathbf{x} \in \mathbb{R}^m$. -/
theorem overlapQuadForm_nonneg {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam x : Fin m → ℝ) :
    0 ≤ overlapQuadForm Δ2 lam x := by
  classical
  by_cases hΔ2 : Δ2.IsSymm
  · rw [overlapQuadForm_eq_sum_eigenvalues hΔ2]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  · rw [overlapQuadForm_def]; dsimp only [symmProfileAbs]
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hΔ2]; simp

/-- Spectral expansion of the entries of `symmProfile Δ2 lam`. -/
theorem symmProfile_apply_eq_sum_eigenvalues {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : Δ2.IsSymm) (lam : Fin m → ℝ) (s t : Fin m) :
    symmProfile Δ2 lam s t =
      let hM := symmProfile_isHermitian hΔ2 (lam := lam)
      ∑ j : Fin m, hM.eigenvalues j * (hM.eigenvectorBasis j).ofLp s *
        (hM.eigenvectorBasis j).ofLp t := by
  classical
  let hM := symmProfile_isHermitian hΔ2 (lam := lam)
  let b := hM.eigenvectorBasis
  let et : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single t 1)
  have het : et = ∑ j : Fin m, (b.repr et).ofLp j • b j := (b.sum_repr et).symm
  have hinner_et : ∀ j : Fin m, (b.repr et).ofLp j = (b j).ofLp t := by
    intro j
    rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
    simp [et, Pi.single_apply]
  have hmul_lhs : ((symmProfile Δ2 lam).mulVec et.ofLp) s = symmProfile Δ2 lam s t := by
    simp [Matrix.mulVec, dotProduct, et, Pi.single_apply]
  have het_ofLp : et.ofLp = ∑ j : Fin m, (b j).ofLp t • (b j).ofLp := by
    have h1 := congrArg WithLp.ofLp het
    simpa [hinner_et] using h1
  rw [← hmul_lhs, het_ofLp, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM.mulVec_eigenvectorBasis j, Pi.smul_apply, smul_eq_mul]
  dsimp only [b]; ring

/-- Pointwise dominance of the indefinite quadratic form by $\mathcal{P}(\mathbf{x})$:
$|\mathbf{x}^\top \Lambda \Delta^2 \Lambda \mathbf{x}| \le \mathcal{P}(\mathbf{x})$. -/
theorem symmProfile_quad_abs_le_overlapQuadForm {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : Δ2.IsSymm) (lam x : Fin m → ℝ) :
    |∑ s : Fin m, ∑ t : Fin m,
      (Real.sqrt (lam s) * x s) * symmProfile Δ2 lam s t * (Real.sqrt (lam t) * x t)| ≤
      overlapQuadForm Δ2 lam x := by
  let hM := symmProfile_isHermitian hΔ2 (lam := lam)
  have hquad :
      (∑ s : Fin m, ∑ t : Fin m,
        (Real.sqrt (lam s) * x s) * symmProfile Δ2 lam s t * (Real.sqrt (lam t) * x t)) =
      ∑ j : Fin m, hM.eigenvalues j *
        (∑ s : Fin m, (hM.eigenvectorBasis j).ofLp s * (Real.sqrt (lam s) * x s)) ^ 2 := by
    simp_rw [symmProfile_apply_eq_sum_eigenvalues hΔ2]
    have hterm : ∀ s t : Fin m,
        (Real.sqrt (lam s) * x s) *
          (∑ j : Fin m, hM.eigenvalues j * (hM.eigenvectorBasis j).ofLp s *
            (hM.eigenvectorBasis j).ofLp t) * (Real.sqrt (lam t) * x t) =
        ∑ j : Fin m, hM.eigenvalues j *
          ((hM.eigenvectorBasis j).ofLp s * (Real.sqrt (lam s) * x s)) *
          ((hM.eigenvectorBasis j).ofLp t * (Real.sqrt (lam t) * x t)) := by
      intro s t; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    ring
  rw [hquad, overlapQuadForm_eq_sum_eigenvalues hΔ2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have habs_sq :
      |(∑ s : Fin m, (hM.eigenvectorBasis j).ofLp s * (Real.sqrt (lam s) * x s)) ^ 2| =
      (∑ s : Fin m, (hM.eigenvectorBasis j).ofLp s * (Real.sqrt (lam s) * x s)) ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  rw [abs_mul, habs_sq]

/-- When $\Delta^2$ is positive semidefinite, `symmProfileAbs Δ2 lam = symmProfile Δ2 lam` and
the quadratic form coincides identically with $\mathcal{P}(\mathbf{x})$. -/
theorem symmProfileAbs_eq_symmProfile_of_posSemidef {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2_psd : Δ2.PosSemidef) (lam : Fin m → ℝ) :
    symmProfileAbs Δ2 lam = symmProfile Δ2 lam := by
  have hΔ2 : Δ2.IsSymm := by
    ext s t; have h := congrFun (congrFun hΔ2_psd.isHermitian t) s; simp at h; exact h.symm
  let hM := symmProfile_isHermitian hΔ2 (lam := lam)
  have heig_nonneg : ∀ j : Fin m, 0 ≤ hM.eigenvalues j := by
    intro j
    let v := hM.eigenvectorBasis j
    have hv : (symmProfile Δ2 lam).mulVec v.ofLp = hM.eigenvalues j • v.ofLp :=
      hM.mulVec_eigenvectorBasis j
    have hinner_v : dotProduct v.ofLp v.ofLp = 1 := by
      have hn := hM.eigenvectorBasis.orthonormal.1 j
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow] at hn
      simpa [dotProduct, sq] using hn
    have hquad : 0 ≤ dotProduct v.ofLp ((symmProfile Δ2 lam).mulVec v.ofLp) := by
      have hw : dotProduct v.ofLp ((symmProfile Δ2 lam).mulVec v.ofLp) =
          dotProduct (fun s ↦ Real.sqrt (lam s) * v.ofLp s)
            (Δ2.mulVec (fun s ↦ Real.sqrt (lam s) * v.ofLp s)) := by
        simp only [dotProduct, Matrix.mulVec, symmProfile_eq_symmScaledMatrix,
          symmScaledMatrix_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        have hst : Δ2 t s = Δ2 s t := congrFun (congrFun hΔ2 s) t
        rw [hst]; ring
      rw [hw]
      exact hΔ2_psd.dotProduct_mulVec_nonneg _
    rw [hv, dotProduct_smul, hinner_v, smul_eq_mul, mul_one] at hquad
    exact hquad
  ext s t
  rw [symmProfileAbs_apply hΔ2, symmProfile_apply_eq_sum_eigenvalues hΔ2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (heig_nonneg j)]

/-- Coordinate domination of $(\Delta^2 \Lambda \mathbf{x})_s^2$ by the overlap quadratic form
$\mathcal{P}(\mathbf{x})$: for every $s$ with $\lambda_s > 0$,
$((\Delta^2 \Lambda \mathbf{x})_s)^2 \le (\mathcal{V}_{s, s} / \lambda_s) \mathcal{P}(\mathbf{x})$.
-/
theorem coord_mulVec_sq_le_overlapQuadForm {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : ∀ s, 0 < lam s) (x : Fin m → ℝ) (s : Fin m) :
    ((Δ2 * Matrix.diagonal lam).mulVec x s) ^ 2 ≤
      (symmProfileAbs Δ2 lam s s / lam s) * overlapQuadForm Δ2 lam x := by
  let hM := symmProfile_isHermitian hΔ2 (lam := lam)
  have hscaled :
      Real.sqrt (lam s) * (Δ2 * Matrix.diagonal lam).mulVec x s =
      ∑ j : Fin m, hM.eigenvalues j * (hM.eigenvectorBasis j).ofLp s *
        (∑ t : Fin m, (hM.eigenvectorBasis j).ofLp t * (Real.sqrt (lam t) * x t)) := by
    have hrow : Real.sqrt (lam s) * (Δ2 * Matrix.diagonal lam).mulVec x s =
        ∑ t : Fin m, symmProfile Δ2 lam s t * (Real.sqrt (lam t) * x t) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        symmProfile_eq_symmScaledMatrix, symmScaledMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      calc Real.sqrt (lam s) * (Δ2 s t * lam t * x t)
          = Real.sqrt (lam s) * Δ2 s t * (Real.sqrt (lam t) * Real.sqrt (lam t)) * x t := by
            rw [Real.mul_self_sqrt (hlam t).le]; ring
        _ = _ := by ring
    rw [hrow]
    simp_rw [symmProfile_apply_eq_sum_eigenvalues hΔ2, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  let a : Fin m → ℝ := fun j ↦
    Real.sqrt |hM.eigenvalues j| * (hM.eigenvectorBasis j).ofLp s
  let b : Fin m → ℝ := fun j ↦
    (if 0 ≤ hM.eigenvalues j then 1 else -1) * Real.sqrt |hM.eigenvalues j| *
      (∑ t : Fin m, (hM.eigenvectorBasis j).ofLp t * (Real.sqrt (lam t) * x t))
  have hab : ∀ j : Fin m,
      hM.eigenvalues j * (hM.eigenvectorBasis j).ofLp s *
        (∑ t : Fin m, (hM.eigenvectorBasis j).ofLp t * (Real.sqrt (lam t) * x t)) = a j * b j := by
    intro j; dsimp only [a, b]
    set S := ∑ t : Fin m, (hM.eigenvectorBasis j).ofLp t * (Real.sqrt (lam t) * x t)
    split_ifs with hj
    · have h1 : Real.sqrt |hM.eigenvalues j| * Real.sqrt |hM.eigenvalues j| =
          hM.eigenvalues j := by
        rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg hj]
      calc hM.eigenvalues j * (hM.eigenvectorBasis j).ofLp s * S
          = (Real.sqrt |hM.eigenvalues j| * Real.sqrt |hM.eigenvalues j|) *
              (hM.eigenvectorBasis j).ofLp s * S := by rw [h1]
        _ = _ := by ring
    · push Not at hj
      have h1 : Real.sqrt |hM.eigenvalues j| * Real.sqrt |hM.eigenvalues j| =
          -hM.eigenvalues j := by
        rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_neg hj]
      calc hM.eigenvalues j * (hM.eigenvectorBasis j).ofLp s * S
          = -(-hM.eigenvalues j) * (hM.eigenvectorBasis j).ofLp s * S := by ring
        _ = -(Real.sqrt |hM.eigenvalues j| * Real.sqrt |hM.eigenvalues j|) *
              (hM.eigenvectorBasis j).ofLp s * S := by rw [h1]
        _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) a b
  have ha_sq : ∑ j : Fin m, a j ^ 2 = symmProfileAbs Δ2 lam s s := by
    rw [symmProfileAbs_apply hΔ2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  have hb_sq : ∑ j : Fin m, b j ^ 2 = overlapQuadForm Δ2 lam x := by
    rw [overlapQuadForm_eq_sum_eigenvalues hΔ2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [b]
    have hsgn : (if 0 ≤ hM.eigenvalues j then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [mul_pow, mul_pow, hsgn, Real.sq_sqrt (abs_nonneg _)]; ring
  have hmul_sq : lam s * ((Δ2 * Matrix.diagonal lam).mulVec x s) ^ 2 ≤
      symmProfileAbs Δ2 lam s s * overlapQuadForm Δ2 lam x := by
    calc lam s * ((Δ2 * Matrix.diagonal lam).mulVec x s) ^ 2
        = (Real.sqrt (lam s) * (Δ2 * Matrix.diagonal lam).mulVec x s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hlam s).le]
      _ = (∑ j : Fin m, a j * b j) ^ 2 := by
          rw [hscaled]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hab j
      _ ≤ (∑ j : Fin m, a j ^ 2) * (∑ j : Fin m, b j ^ 2) := hcs
      _ = symmProfileAbs Δ2 lam s s * overlapQuadForm Δ2 lam x := by rw [ha_sq, hb_sq]
  rw [div_mul_eq_mul_div, le_div_iff₀ (hlam s)]
  linarith

/-- Determinant formula $\det(I_m - c \mathcal{V}) = \prod_{j=1}^m (1 - c |\mu_j|)$ via the
orthogonal eigenbasis of $\Lambda^{1/2} \Delta^2 \Lambda^{1/2}$. -/
theorem det_one_sub_smul_symmProfileAbs {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : Δ2.IsSymm) (lam : Fin m → ℝ) (c : ℝ) :
    (1 - c • symmProfileAbs Δ2 lam).det =
      let hM := symmProfile_isHermitian hΔ2 (lam := lam)
      ∏ j : Fin m, (1 - c * |hM.eigenvalues j|) := by
  let hM := symmProfile_isHermitian hΔ2 (lam := lam)
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun s j ↦ (hM.eigenvectorBasis j).ofLp s
  have hUTU : Uᵀ * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U, Matrix.one_apply]
    have horth := hM.eigenvectorBasis.orthonormal.2
    by_cases hj : j₁ = j₂
    · subst hj
      have hn := hM.eigenvectorBasis.orthonormal.1 j₁
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow] at hn
      simpa [sq] using hn
    · have hi := horth hj
      dsimp only at hi
      rw [PiLp.inner_apply] at hi
      simpa [hj, mul_comm] using hi
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have hdecomp : 1 - c • symmProfileAbs Δ2 lam =
      U * Matrix.diagonal (fun j : Fin m ↦ 1 - c * |hM.eigenvalues j|) * Uᵀ := by
    ext s t
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      symmProfileAbs_apply hΔ2, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, U, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hUUT_st : ∑ j : Fin m, (hM.eigenvectorBasis j).ofLp s * (hM.eigenvectorBasis j).ofLp t =
        if s = t then 1 else 0 := by
      have h1 := congrFun (congrFun hUUT s) t
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U,
        Matrix.one_apply] using h1
    rw [← hUUT_st, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUUT,
    Matrix.det_one, one_mul, Matrix.det_diagonal]

/-- Positivity of $\det(I_m - c \mathcal{V})$ whenever $0 \le c < \beta_c(\Delta^2, \lambda)^2$. -/
theorem det_one_sub_smul_symmProfileAbs_pos {m : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : Δ2.IsSymm) (lam : Fin m → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < (βc Δ2 lam) ^ 2) :
    0 < (1 - c • symmProfileAbs Δ2 lam).det := by
  rw [det_one_sub_smul_symmProfileAbs hΔ2]
  refine Finset.prod_pos fun j _ ↦ ?_
  have heig := abs_eigenvalues_symmProfile_le_inv_sq_βc hΔ2 lam j
  have hρ_nn : 0 ≤ mskSpectralRadius Δ2 lam := mskSpectralRadius_nonneg Δ2 lam
  have hβc_sq : (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam ≤ 1 := by
    rw [βc_def, inv_pow, Real.sq_sqrt hρ_nn]
    rcases eq_or_lt_of_le hρ_nn with h0 | hpos
    · simp [← h0]
    · exact le_of_eq (inv_mul_cancel₀ hpos.ne')
  have hinv_eq : (βc Δ2 lam)⁻¹ ^ 2 = mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_inv, Real.sq_sqrt hρ_nn]
  rw [hinv_eq] at heig
  have hmul : c * |(symmProfile_isHermitian hΔ2 (lam := lam)).eigenvalues j| ≤
      c * mskSpectralRadius Δ2 lam := mul_le_mul_of_nonneg_left heig hc0
  have hlt1 : c * mskSpectralRadius Δ2 lam < 1 := by
    rcases eq_or_lt_of_le hρ_nn with h0 | hpos
    · simp [← h0]
    · have : c * mskSpectralRadius Δ2 lam < (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam :=
        mul_lt_mul_of_pos_right hc hpos
      linarith
  linarith

end SpectralProfileAndQuadraticForm

section ErratumCounterexample

/-- **Erratum 1 counterexample (`main.tex:98-101`, Theorem 1.7)**:
The paper states Theorem 1.7 for all $\gamma \in \mathbb{R}$ satisfying
$2\gamma < \beta_c^2 - 4\alpha\beta^2$, omitting the lower bound $0 \le \gamma$. When $\gamma < 0$
is sufficiently negative ($\gamma = -20$ for the $2$-species symmetric model $\Delta^2 = I_2$,
$\lambda = (1/2, 1/2)$, $N = 4$, $|I_0| = |I_1| = 2$, $\beta = 0$, $h = 0$, $\mathbf{q} = 0$), the
right-hand side $\det(I - (2\gamma + 4\alpha\beta^2)\mathcal{V})^{-1/2} = 1/21$ is strictly
smaller than the quenched two-replica expectation
$\nu(\exp(\gamma N \mathcal{P}(\mathbf{R}_{12} - \mathbf{q}))) \ge 1/4$. -/
theorem erratum_thm1_negative_gamma_counterexample :
    let Δ2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let species : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    let β : ℝ := 0
    let h : ℝ := 0
    let q : Fin 2 → ℝ := 0
    let γ : ℝ := -20
    IsSpeciesWeights lam ∧
    (∀ s t, 0 ≤ Δ2 s t) ∧
    Δ2.IsSymm ∧
    (∀ s, lamN 4 species s = lam s) ∧
    β < β₀ Δ2 lam ∧
    2 * γ < (βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2 ∧
    ∀ g : Fin 4 → Fin 4 → ℝ,
      ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) • symmProfileAbs Δ2 lam).det) ^
        (-(1 / 2 : ℝ)) <
      ∑ σ₁ : Fin 4 → Bool, ∑ σ₂ : Fin 4 → Bool,
        (isingBoltzmannWeight 1 (mskCoupling β 4 g) (fun _ ↦ h) σ₁ / mskPartition β h 4 g) *
        (isingBoltzmannWeight 1 (mskCoupling β 4 g) (fun _ ↦ h) σ₂ / mskPartition β h 4 g) *
        Real.exp
          (γ * 4 * overlapQuadForm Δ2 lam (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s)) := by
  intro Δ2 lam species β h q γ
  have hlam : IsSpeciesWeights lam := ⟨le_rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp [lam]⟩
  have hΔ2_nn : ∀ s t, 0 ≤ Δ2 s t := fun s t ↦ by
    simp only [Δ2, Matrix.one_apply]; split_ifs <;> norm_num
  have hΔ2_symm : Δ2.IsSymm := Matrix.isSymm_one
  have hΔ2_psd : Δ2.PosSemidef := Matrix.PosSemidef.one
  have hc0 : (Finset.univ.filter (fun i : Fin 4 ↦ species i = 0)).card = 2 := by decide
  have hc1 : (Finset.univ.filter (fun i : Fin 4 ↦ species i = 1)).card = 2 := by decide
  have hlamN : ∀ s, lamN 4 species s = lam s := by
    intro s; rw [lamN_def, speciesSet_def]
    fin_cases s <;> simp [hc0, hc1, lam] <;> norm_num
  have hsymm_eq : symmProfile Δ2 lam = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext s t; fin_cases s <;> fin_cases t <;>
      simp [symmProfile_eq_symmScaledMatrix, symmScaledMatrix_apply, Δ2, lam, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hρ : mskSpectralRadius Δ2 lam = 1 / 2 := by
    rw [mskSpectralRadius_def, ← symmProfile_eq_symmScaledMatrix, hsymm_eq, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hone_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
      have : Nonempty (Fin 2) := ⟨0⟩
      exact CStarRing.norm_one
    rw [hone_norm, mul_one]
  have hβc_sq : (βc Δ2 lam) ^ 2 = 2 := by
    rw [βc_def, hρ, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hβ0_pos : 0 < β₀ Δ2 lam :=
    β₀_pos Δ2 (fun _ ↦ by norm_num) ⟨0, 0, by simp [Δ2]⟩
  refine ⟨hlam, hΔ2_nn, hΔ2_symm, hlamN, by simpa [β] using hβ0_pos,
    by rw [hβc_sq]; simp [β, γ]; norm_num, fun g ↦ ?_⟩
  have hV_eq : symmProfileAbs Δ2 lam = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [symmProfileAbs_eq_symmProfile_of_posSemidef hΔ2_psd, hsymm_eq]
  have hdet : (1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) • symmProfileAbs Δ2 lam).det =
      441 := by
    rw [hV_eq]
    have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
          ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (21 : ℝ)) := by
      ext s t; fin_cases s <;> fin_cases t <;> simp [β, γ] <;> norm_num
    rw [hmat, Matrix.det_diagonal]; norm_num
  have hrhs_det :
      ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) • symmProfileAbs Δ2 lam).det) ^
        (-(1 / 2 : ℝ)) = 1 / 21 := by
    rw [hdet]
    have h441 : (441 : ℝ) = (21 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h441, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hZ : ∀ g' : Fin 4 → Fin 4 → ℝ, mskPartition β h 4 g' = 16 := by
    intro g'
    have hfin : @Finset.univ (Fin 4 → Bool) (Fintype.ofFinite _) = Finset.univ := by
      congr 1; exact Subsingleton.elim _ _
    rw [mskPartition_def, isingPartition_def, hfin]
    have hw : ∀ σ : Fin 4 → Bool,
        isingBoltzmannWeight 1 (mskCoupling β 4 g') (fun _ ↦ h) σ = 1 := by
      intro σ; simp [isingBoltzmannWeight_def, isingHamiltonian_def, β, h]
    simp_rw [hw]
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hrhs_det, hZ]
  have hw_one : ∀ σ : Fin 4 → Bool,
      isingBoltzmannWeight 1 (mskCoupling β 4 g) (fun _ ↦ h) σ / 16 = 1 / 16 := by
    intro σ; simp [isingBoltzmannWeight_def, isingHamiltonian_def, β, h]
  simp_rw [hw_one]
  let τ₀ : Fin 4 → Bool := ![true, false, true, false]
  have hinner_ge : ∀ σ₁ : Fin 4 → Bool,
      (1 / 256 : ℝ) ≤ ∑ σ₂ : Fin 4 → Bool,
        (1 / 16 : ℝ) * ((1 / 16 : ℝ) *
          Real.exp (γ * 4 * overlapQuadForm Δ2 lam
            (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s))) := by
    intro σ₁
    let σ₂ : Fin 4 → Bool := fun i ↦ if τ₀ i then σ₁ i else !(σ₁ i)
    have hR0 : (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s) = 0 := by
      ext s; fin_cases s <;>
        simp [speciesOverlap_def, speciesSet_def, Finset.sum_filter, Fin.sum_univ_four,
          species, σ₂, τ₀, q, isingSpin_def] <;>
        cases σ₁ 0 <;> cases σ₁ 1 <;> cases σ₁ 2 <;> cases σ₁ 3 <;> norm_num
    have hterm_ge : (1 / 16 : ℝ) * ((1 / 16 : ℝ) *
        Real.exp (γ * 4 * overlapQuadForm Δ2 lam
          (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s))) = 1 / 256 := by
      rw [hR0]; simp [overlapQuadForm_def]; norm_num
    have hsingle := Finset.single_le_sum
      (f := fun ω : Fin 4 → Bool ↦ (1 / 16 : ℝ) * ((1 / 16 : ℝ) *
        Real.exp (γ * 4 * overlapQuadForm Δ2 lam
          (fun s ↦ speciesOverlap species σ₁ ω s - q s))))
      (fun _ _ ↦ by positivity) (Finset.mem_univ σ₂)
    linarith
  have houter := Finset.sum_le_sum fun σ₁ (_ : σ₁ ∈ (Finset.univ : Finset (Fin 4 → Bool))) ↦
    hinner_ge σ₁
  have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by decide
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at houter
  have hmul_val : (16 : ℝ) * (1 / 256) = 1 / 16 := by norm_num
  rw [hmul_val] at houter
  have houter' : (1 / 16 : ℝ) ≤ ∑ x : Fin 4 → Bool, ∑ x_1 : Fin 4 → Bool,
      (1 / 16 : ℝ) * (1 / 16 : ℝ) *
        Real.exp (γ * 4 * overlapQuadForm Δ2 lam
          (fun s ↦ speciesOverlap species x x_1 s - q s)) := by
    have hrw : ∀ x x_1 : Fin 4 → Bool,
        (1 / 16 : ℝ) * ((1 / 16 : ℝ) *
          Real.exp (γ * 4 * overlapQuadForm Δ2 lam
            (fun s ↦ speciesOverlap species x x_1 s - q s))) =
        (1 / 16 : ℝ) * (1 / 16 : ℝ) *
          Real.exp (γ * 4 * overlapQuadForm Δ2 lam
            (fun s ↦ speciesOverlap species x x_1 s - q s)) := fun _ _ ↦ by ring
    simpa only [hrw] using houter
  linarith

end ErratumCounterexample

section GaussianHelpersAndDecoupledReference

/-- Standard Gaussian quadratic moment generating function: for $c < 1 / 2$,
$\int \exp(c x^2)\, d\mathcal{N}(0, 1)(x) = (1 - 2 c)^{-1/2}$. -/
theorem gaussianReal_mgf_sq {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, Real.exp (c * x ^ 2) ∂gaussianReal 0 1 = (1 - 2 * c) ^ (-(1 / 2 : ℝ)) := by
  have h1mc_pos : 0 < 1 - 2 * c := by linarith
  set a : ℝ := Real.sqrt (1 - 2 * c)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr h1mc_pos
  have ha_sq : a ^ 2 = 1 - 2 * c := Real.sq_sqrt h1mc_pos.le
  have hpdf_eq : ∀ x : ℝ,
      Real.exp (c * x ^ 2) * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 (a * x) := by
    intro x
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (c * x ^ 2) * Real.exp (-x ^ 2 / 2) =
        Real.exp (-(a * x) ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      calc c * x ^ 2 + -x ^ 2 / 2
          = -((1 - 2 * c) * x ^ 2) / 2 := by ring
        _ = -(a ^ 2 * x ^ 2) / 2 := by rw [ha_sq]
        _ = -(a * x) ^ 2 / 2 := by ring
    calc Real.exp (c * x ^ 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (√(2 * Real.pi))⁻¹ * (Real.exp (c * x ^ 2) * Real.exp (-x ^ 2 / 2)) := by ring
      _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(a * x) ^ 2 / 2) := by rw [hexp]
  have hint_prod : Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2) * gaussianPDFReal 0 1 x) := by
    have hcomp : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 (a * x)) :=
      (integrable_gaussianPDFReal 0 1).comp_mul_left' ha_pos.ne'
    exact hcomp.congr (Filter.Eventually.of_forall fun x ↦ (hpdf_eq x).symm)
  have hint_gauss : Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    refine hint_prod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [toReal_gaussianPDF]
  refine ⟨hint_gauss, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [smul_eq_mul]
  have hint_eq : (∫ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2)) =
      ∫ x : ℝ, gaussianPDFReal 0 1 (a * x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [mul_comm, hpdf_eq])
  rw [hint_eq, Measure.integral_comp_mul_left (fun y ↦ gaussianPDFReal 0 1 y) a,
    integral_gaussianPDFReal_eq_one 0 (by norm_num), smul_eq_mul, mul_one,
    abs_inv, abs_of_pos ha_pos]
  dsimp only [a]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1mc_pos.le]

/-- Hoeffding's lemma for a $\{\pm 1\}$-valued Rademacher random variable with mean $q \in [-1, 1]$:
$\frac{1+q}{2} e^{t(1-q)} + \frac{1-q}{2} e^{t(-1-q)} \le e^{t^2 / 2}$. -/
theorem hoeffding_rademacher {q : ℝ} (hq : q ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    ((1 + q) / 2) * Real.exp (t * (1 - q)) + ((1 - q) / 2) * Real.exp (t * (-1 - q)) ≤
      Real.exp ((1 / 2 : ℝ) * t ^ 2) := by
  let g : ℝ → ℝ := fun x ↦
    ((1 + q) / 2) * Real.exp (x * (1 - q)) + ((1 - q) / 2) * Real.exp (x * (-1 - q))
  let g' : ℝ → ℝ := fun x ↦
    ((1 + q) / 2) * (1 - q) * Real.exp (x * (1 - q)) +
      ((1 - q) / 2) * (-1 - q) * Real.exp (x * (-1 - q))
  let g'' : ℝ → ℝ := fun x ↦
    ((1 + q) / 2) * (1 - q) ^ 2 * Real.exp (x * (1 - q)) +
      ((1 - q) / 2) * (-1 - q) ^ 2 * Real.exp (x * (-1 - q))
  have hg_pos : ∀ x : ℝ, 0 < g x := by
    intro x
    have h1 : 0 ≤ ((1 + q) / 2) * Real.exp (x * (1 - q)) :=
      mul_nonneg (by linarith [hq.1]) (Real.exp_pos _).le
    have h2 : 0 ≤ ((1 - q) / 2) * Real.exp (x * (-1 - q)) :=
      mul_nonneg (by linarith [hq.2]) (Real.exp_pos _).le
    dsimp only [g]
    rcases lt_or_eq_of_le h1 with hp1 | hz1
    · linarith
    · have hq1 : (1 + q) / 2 = 0 := by
        have := mul_eq_zero.mp hz1.symm
        exact this.resolve_right (Real.exp_pos _).ne'
      have h2pos : 0 < ((1 - q) / 2) * Real.exp (x * (-1 - q)) :=
        mul_pos (by linarith) (Real.exp_pos _)
      linarith
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have d1 : HasDerivAt (fun y : ℝ ↦ ((1 + q) / 2) * Real.exp (y * (1 - q)))
        (((1 + q) / 2) * (1 - q) * Real.exp (x * (1 - q))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y * (1 - q)) (1 - q) x := by
        simpa using (hasDerivAt_id x).mul_const (1 - q)
      convert (hlin.exp.const_mul ((1 + q) / 2)) using 1; ring
    have d2 : HasDerivAt (fun y : ℝ ↦ ((1 - q) / 2) * Real.exp (y * (-1 - q)))
        (((1 - q) / 2) * (-1 - q) * Real.exp (x * (-1 - q))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y * (-1 - q)) (-1 - q) x := by
        simpa using (hasDerivAt_id x).mul_const (-1 - q)
      convert (hlin.exp.const_mul ((1 - q) / 2)) using 1; ring
    exact d1.add d2
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (g'' x) x := by
    intro x
    have d1 : HasDerivAt (fun y : ℝ ↦ ((1 + q) / 2) * (1 - q) * Real.exp (y * (1 - q)))
        (((1 + q) / 2) * (1 - q) ^ 2 * Real.exp (x * (1 - q))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y * (1 - q)) (1 - q) x := by
        simpa using (hasDerivAt_id x).mul_const (1 - q)
      convert (hlin.exp.const_mul (((1 + q) / 2) * (1 - q))) using 1; ring
    have d2 : HasDerivAt (fun y : ℝ ↦ ((1 - q) / 2) * (-1 - q) * Real.exp (y * (-1 - q)))
        (((1 - q) / 2) * (-1 - q) ^ 2 * Real.exp (x * (-1 - q))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y * (-1 - q)) (-1 - q) x := by
        simpa using (hasDerivAt_id x).mul_const (-1 - q)
      convert (hlin.exp.const_mul (((1 - q) / 2) * (-1 - q))) using 1; ring
    exact d1.add d2
  let ψ : ℝ → ℝ := fun x ↦ Real.log (g x) - (1 / 2 : ℝ) * x ^ 2
  let ψ' : ℝ → ℝ := fun x ↦ g' x / g x - x
  let ψ'' : ℝ → ℝ := fun x ↦ (g'' x * g x - g' x ^ 2) / g x ^ 2 - 1
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := by
    intro x
    have hlog := (hg_deriv x).log (hg_pos x).ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
      convert ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)) using 1; ring
    exact hlog.sub hsq
  have hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := by
    intro x
    have hdiv := (hg'_deriv x).div (hg_deriv x) (hg_pos x).ne'
    convert hdiv.sub (hasDerivAt_id x) using 1
    · ext y; rfl
    · dsimp only [ψ'']; ring
  have hψ''_nonpos : ∀ x : ℝ, ψ'' x ≤ 0 := by
    intro x
    set A : ℝ := ((1 + q) / 2) * Real.exp (x * (1 - q))
    set B : ℝ := ((1 - q) / 2) * Real.exp (x * (-1 - q))
    have hA : 0 ≤ A := mul_nonneg (by linarith [hq.1]) (Real.exp_pos _).le
    have hB : 0 ≤ B := mul_nonneg (by linarith [hq.2]) (Real.exp_pos _).le
    have hnum : g'' x * g x - g' x ^ 2 = 4 * A * B := by
      dsimp only [g, g', g'', A, B]; ring
    have hden : g x ^ 2 = (A + B) ^ 2 := by dsimp only [g, A, B]
    have h4AB : 4 * A * B ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    dsimp only [ψ'']
    rw [hnum, hden, sub_nonpos, div_le_one (sq_pos_of_pos (hg_pos x))]
    exact h4AB
  have hψ'_anti : AntitoneOn ψ' Set.univ :=
    antitoneOn_of_deriv_nonpos convex_univ
      (Differentiable.continuous fun x ↦ (hψ'_deriv x).differentiableAt).continuousOn
      (fun x _ ↦ (hψ'_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [(hψ'_deriv x).deriv]; exact hψ''_nonpos x)
  have hψ'0 : ψ' 0 = 0 := by
    dsimp only [ψ', g, g']
    simp only [zero_mul, Real.exp_zero, mul_one, sub_zero]
    have hden1 : (1 + q) / 2 + (1 - q) / 2 = 1 := by ring
    have hnum0 : (1 + q) / 2 * (1 - q) + (1 - q) / 2 * (-1 - q) = 0 := by ring
    rw [hden1, hnum0, zero_div]
  have hψ_cont : Continuous ψ :=
    Differentiable.continuous fun x ↦ (hψ_deriv x).differentiableAt
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, g]
    simp only [zero_mul, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    have hden1 : (1 + q) / 2 + (1 - q) / 2 = 1 := by ring
    rw [hden1, Real.log_one]; ring
  have hψ_le_zero : ψ t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn ψ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ_cont.continuousOn
          (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [interior_Ici] at hx
            rw [(hψ_deriv x).deriv, ← hψ'0]
            exact hψ'_anti trivial trivial hx.le)
      calc ψ t ≤ ψ 0 := hanti Set.self_mem_Ici ht ht
        _ = 0 := hψ0
    · have hmono : MonotoneOn ψ (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0) hψ_cont.continuousOn
          (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [interior_Iic] at hx
            rw [(hψ_deriv x).deriv, ← hψ'0]
            exact hψ'_anti trivial trivial hx.le)
      calc ψ t ≤ ψ 0 := hmono ht Set.self_mem_Iic ht
        _ = 0 := hψ0
  have hlog_le : Real.log (g t) ≤ (1 / 2 : ℝ) * t ^ 2 := by
    dsimp only [ψ] at hψ_le_zero; linarith
  calc g t = Real.exp (Real.log (g t)) := (Real.exp_log (hg_pos t)).symm
    _ ≤ Real.exp ((1 / 2 : ℝ) * t ^ 2) := Real.exp_le_exp.mpr hlog_le

/-- Chebyshev's association inequality on a finite probability distribution: if $f, g$ are
comonotone, then $(\sum w_a f_a)(\sum w_b g_b) \le \sum w_a f_a g_a$. -/
theorem chebyshev_assoc_sum {α : Type*} [Fintype α]
    {w f g : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (hmono : ∀ a b : α, 0 ≤ (f a - f b) * (g a - g b)) :
    (∑ a : α, w a * f a) * (∑ b : α, w b * g b) ≤ ∑ a : α, w a * f a * g a := by
  have hnn : 0 ≤ ∑ a : α, ∑ b : α, w a * w b * ((f a - f b) * (g a - g b)) :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (mul_nonneg (hw a) (hw b)) (hmono a b)
  have hexp :
      (∑ a : α, ∑ b : α, w a * w b * ((f a - f b) * (g a - g b))) =
      2 * (∑ a : α, w a * f a * g a) - 2 * ((∑ a : α, w a * f a) * (∑ b : α, w b * g b)) := by
    have hterm : ∀ a b : α,
        w a * w b * ((f a - f b) * (g a - g b)) =
        (w a * f a * g a) * w b - (w a * f a) * (w b * g b) -
          (w a * g a) * (w b * f b) + w a * (w b * f b * g b) := fun a b ↦ by ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hw_sum]
    ring
  linarith

end GaussianHelpersAndDecoupledReference

section ReplicaSmartPathAndTheorem17

/-- Partition function $Z_h(x) = \sum_{\sigma \in \{\pm 1\}^N} \exp(x(\sigma) + h \sum_i \sigma_i)$
parametrized by a disorder field $x : (\mathrm{Fin}\, N \to \mathrm{Bool}) \to \mathbb{R}$. -/
noncomputable def replicaPartition {N : ℕ} (h : ℝ)
    (x : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (x σ + h * ∑ i : Fin N, isingSpin (σ i))

/-- Definitional unfolding of `replicaPartition`. -/
theorem replicaPartition_def {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) :
    replicaPartition h x =
      ∑ σ : Fin N → Bool, Real.exp (x σ + h * ∑ i : Fin N, isingSpin (σ i)) := by
  unfold replicaPartition; rfl

private lemma replicaPartition_pos {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) :
    0 < replicaPartition h x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs probability weight $w_h(x, \sigma)$ for configuration $\sigma$ under disorder field
$x$. -/
noncomputable def replicaWeight {N : ℕ} (h : ℝ)
    (x : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) : ℝ :=
  Real.exp (x σ + h * ∑ i : Fin N, isingSpin (σ i)) / replicaPartition h x

/-- Definitional unfolding of `replicaWeight`. -/
theorem replicaWeight_def {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    replicaWeight h x σ =
      Real.exp (x σ + h * ∑ i : Fin N, isingSpin (σ i)) / replicaPartition h x := by
  unfold replicaWeight; rfl

private lemma replicaWeight_pos {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    0 < replicaWeight h x σ :=
  div_pos (Real.exp_pos _) (replicaPartition_pos h x)

private lemma sum_replicaWeight {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) :
    ∑ σ : Fin N → Bool, replicaWeight h x σ = 1 := by
  simp only [replicaWeight, ← Finset.sum_div]
  exact div_self (replicaPartition_pos h x).ne'

/-- At the MSK disorder field, `replicaWeight` agrees with the normalized MSK Gibbs weight. -/
theorem replicaWeight_eq_gibbs {β h : ℝ} {N : ℕ} (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) :
    replicaWeight h
        (fun τ : Fin N → Bool ↦
          (β / Real.sqrt N) *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
              g i j * isingSpin (τ i) * isingSpin (τ j)) σ =
      isingBoltzmannWeight 1 (mskCoupling β N g) (fun _ ↦ h) σ / mskPartition β h N g := by
  have hfin : @Finset.univ (Fin N → Bool) (Fintype.ofFinite _) = Finset.univ := by
    congr 1; exact Subsingleton.elim _ _
  have hw : ∀ τ : Fin N → Bool,
      Real.exp ((β / Real.sqrt N) *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
            g i j * isingSpin (τ i) * isingSpin (τ j) +
        h * ∑ i : Fin N, isingSpin (τ i)) =
      isingBoltzmannWeight 1 (mskCoupling β N g) (fun _ ↦ h) τ := by
    intro τ
    rw [isingBoltzmannWeight_def, neg_one_mul, neg_isingHamiltonian_mskCoupling]
  simp only [replicaWeight, replicaPartition, mskPartition_def, isingPartition_def, hfin, hw]

/-- Two-replica exponential overlap weight
$W_\eta(\sigma_1, \sigma_2) = \exp(\eta N \mathcal{P}(\mathbf{R}_{12} - \mathbf{q}))$. -/
noncomputable def mskOverlapWeight {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (q : Fin m → ℝ) (η : ℝ)
    (σ₁ σ₂ : Fin N → Bool) : ℝ :=
  Real.exp (η * (N : ℝ) *
    overlapQuadForm Δ2 lam (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s))

/-- Definitional unfolding of `mskOverlapWeight`. -/
theorem mskOverlapWeight_def {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (q : Fin m → ℝ) (η : ℝ)
    (σ₁ σ₂ : Fin N → Bool) :
    mskOverlapWeight Δ2 lam species q η σ₁ σ₂ =
      Real.exp (η * (N : ℝ) *
        overlapQuadForm Δ2 lam (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s)) := by
  unfold mskOverlapWeight; rfl

/-- Quenched two-replica overlap moment generating function
$\langle \exp(\eta N \mathcal{P}(\mathbf{R}_{12} - \mathbf{q})) \rangle_x$ as a smooth function of
the disorder field $x : (\mathrm{Fin}\, N \to \mathrm{Bool}) \to \mathbb{R}$. -/
noncomputable def replicaOverlapMgf {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ)
    (x : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
    replicaWeight h x σ₁ * replicaWeight h x σ₂ *
      mskOverlapWeight Δ2 lam species q η σ₁ σ₂

/-- Definitional unfolding of `replicaOverlapMgf`. -/
theorem replicaOverlapMgf_def {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ)
    (x : (Fin N → Bool) → ℝ) :
    replicaOverlapMgf Δ2 lam species q h η x =
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ := by
  unfold replicaOverlapMgf; rfl

private noncomputable def coordProj {N : ℕ} (σ : Fin N → Bool) :
    ((Fin N → Bool) → ℝ) →L[ℝ] ℝ :=
  @ContinuousLinearMap.proj ℝ _ (Fin N → Bool) (fun _ ↦ ℝ) _ _ _ σ

private lemma hasFDerivAt_replicaWeight {N : ℕ} (h : ℝ) (σ : Fin N → Bool)
    (x : (Fin N → Bool) → ℝ) :
    HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦ replicaWeight h y σ)
      ((coordProj σ).smulRight (replicaWeight h x σ) -
        (∑ τ : Fin N → Bool, (coordProj τ).smulRight (replicaWeight h x τ)).smulRight
          (replicaWeight h x σ)) x := by
  have hnum : HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦
      Real.exp (y σ + h * ∑ i : Fin N, isingSpin (σ i)))
      ((coordProj σ).smulRight (Real.exp (x σ + h * ∑ i : Fin N, isingSpin (σ i)))) x := by
    have hlin : HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦
        y σ + h * ∑ i : Fin N, isingSpin (σ i)) (coordProj σ) x :=
      (coordProj σ).hasFDerivAt.add_const _
    refine hlin.exp.congr_fderiv ?_
    ext v; simp [mul_comm]
  have hden_term : ∀ τ : Fin N → Bool,
      HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦
        Real.exp (y τ + h * ∑ i : Fin N, isingSpin (τ i)))
        ((coordProj τ).smulRight
          (Real.exp (x τ + h * ∑ i : Fin N, isingSpin (τ i)))) x := by
    intro τ
    have hlin : HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦
        y τ + h * ∑ i : Fin N, isingSpin (τ i)) (coordProj τ) x :=
      (coordProj τ).hasFDerivAt.add_const _
    refine hlin.exp.congr_fderiv ?_
    ext v; simp [mul_comm]
  have hden : HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦ replicaPartition h y)
      (∑ τ : Fin N → Bool, (coordProj τ).smulRight
        (Real.exp (x τ + h * ∑ i : Fin N, isingSpin (τ i)))) x :=
    HasFDerivAt.fun_sum fun τ _ ↦ hden_term τ
  have hquot := hnum.mul ((hasDerivAt_inv (replicaPartition_pos h x).ne').comp_hasFDerivAt x hden)
  refine hquot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply, coordProj,
    ContinuousLinearMap.proj_apply, sum_apply, replicaWeight, smul_eq_mul, Function.comp_apply]
  field_simp [(replicaPartition_pos h x).ne']
  rw [mul_sub, add_comm, sub_eq_add_neg]
  congr 2
  convert (mul_div_cancel_left₀
    (∑ x_1 : Fin N → Bool, v x_1 * Real.exp (x x_1 + h * ∑ i : Fin N, isingSpin (x_1 i)))
    (replicaPartition_pos h x).ne').symm
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_replicaOverlapMgf {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ)
    (x : (Fin N → Bool) → ℝ) :
    HasFDerivAt (replicaOverlapMgf Δ2 lam species q h η)
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        (replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂) •
          (coordProj σ₁ + coordProj σ₂ -
            (2 : ℝ) • ∑ τ : Fin N → Bool, (coordProj τ).smulRight (replicaWeight h x τ))) x := by
  have hterm : ∀ σ₁ σ₂ : Fin N → Bool,
      HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦
        replicaWeight h y σ₁ * replicaWeight h y σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂)
        ((replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂) •
          (coordProj σ₁ + coordProj σ₂ -
            (2 : ℝ) • ∑ τ : Fin N → Bool, (coordProj τ).smulRight (replicaWeight h x τ))) x := by
    intro σ₁ σ₂
    have h1 := hasFDerivAt_replicaWeight h σ₁ x
    have h2 := hasFDerivAt_replicaWeight h σ₂ x
    have hmul := (h1.mul h2).mul_const (mskOverlapWeight Δ2 lam species q η σ₁ σ₂)
    refine hmul.congr_fderiv ?_
    ext u
    simp only [add_apply, smul_apply, sub_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hinner : ∀ σ₁ : Fin N → Bool,
      HasFDerivAt (fun y : (Fin N → Bool) → ℝ ↦
        ∑ σ₂ : Fin N → Bool,
          replicaWeight h y σ₁ * replicaWeight h y σ₂ *
            mskOverlapWeight Δ2 lam species q η σ₁ σ₂)
        (∑ σ₂ : Fin N → Bool,
          (replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η σ₁ σ₂) •
            (coordProj σ₁ + coordProj σ₂ -
              (2 : ℝ) • ∑ τ : Fin N → Bool, (coordProj τ).smulRight (replicaWeight h x τ))) x :=
    fun σ₁ ↦ HasFDerivAt.fun_sum fun σ₂ _ ↦ hterm σ₁ σ₂
  exact HasFDerivAt.fun_sum fun σ₁ _ ↦ hinner σ₁

private lemma fderiv_replicaOverlapMgf_single {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ)
    (x : (Fin N → Bool) → ℝ) (τ₁ : Fin N → Bool) :
    fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η) x (Pi.single τ₁ 1) =
      2 * replicaWeight h x τ₁ *
        ((∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₂ * mskOverlapWeight Δ2 lam species q η τ₁ σ₂) -
          replicaOverlapMgf Δ2 lam species q h η x) := by
  rw [(hasFDerivAt_replicaOverlapMgf Δ2 lam species q h η x).fderiv]
  simp only [sum_apply, add_apply, smul_apply, sub_apply, coordProj, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, replicaOverlapMgf]
  have h1 :
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ *
          ((if σ₁ = τ₁ then (1 : ℝ) else 0) + (if σ₂ = τ₁ then (1 : ℝ) else 0) -
            2 * replicaWeight h x τ₁)) =
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if σ₁ = τ₁ then replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ else 0) +
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if σ₂ = τ₁ then replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ else 0) -
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        2 * replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ * replicaWeight h x τ₁) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    split_ifs <;> ring
  rw [h1]
  have hfirst :
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if σ₁ = τ₁ then replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ else 0) =
      replicaWeight h x τ₁ *
        ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₂ * mskOverlapWeight Δ2 lam species q η τ₁ σ₂ := by
    have hcollapse : ∀ σ₁ : Fin N → Bool,
        (∑ σ₂ : Fin N → Bool,
          if σ₁ = τ₁ then replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η σ₁ σ₂ else 0) =
        if σ₁ = τ₁ then ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η σ₁ σ₂ else 0 := fun σ₁ ↦ by
      split_ifs <;> simp
    simp_rw [hcollapse, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ by ring
  have hsecond_sym :
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        if σ₂ = τ₁ then replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ else 0) =
      replicaWeight h x τ₁ *
        ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₂ * mskOverlapWeight Δ2 lam species q η τ₁ σ₂ := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [mskOverlapWeight, speciesOverlap_comm]
    ring
  have hthird :
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        2 * replicaWeight h x σ₁ * replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂ * replicaWeight h x τ₁) =
      2 * replicaWeight h x τ₁ *
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η σ₁ σ₂ := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ by ring
  rw [hfirst, hsecond_sym, hthird]; ring

/-- Smoothness (`ContDiff ℝ 2`) of `replicaOverlapMgf` with respect to the disorder field. -/
theorem contDiff_replicaOverlapMgf {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ) :
    ContDiff ℝ 2 (replicaOverlapMgf Δ2 lam species q h η) := by
  have hpart_cd : ContDiff ℝ 2 (replicaPartition (N := N) h) := by
    change ContDiff ℝ 2 (fun x : (Fin N → Bool) → ℝ ↦
      ∑ σ : Fin N → Bool, Real.exp (x σ + h * ∑ i : Fin N, isingSpin (σ i)))
    refine ContDiff.sum fun σ _ ↦ ?_
    exact ((contDiff_pi.mp contDiff_id σ).add contDiff_const).exp
  have hw_cd : ∀ σ : Fin N → Bool, ContDiff ℝ 2 (fun x ↦ replicaWeight h x σ) := by
    intro σ
    refine ContDiff.div ?_ hpart_cd (fun x ↦ (replicaPartition_pos h x).ne')
    exact ((contDiff_pi.mp contDiff_id σ).add contDiff_const).exp
  change ContDiff ℝ 2 (fun x ↦ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
    replicaWeight h x σ₁ * replicaWeight h x σ₂ *
      mskOverlapWeight Δ2 lam species q η σ₁ σ₂)
  refine ContDiff.sum fun σ₁ _ ↦ ContDiff.sum fun σ₂ _ ↦ ?_
  exact ((hw_cd σ₁).mul (hw_cd σ₂)).mul contDiff_const

/-- Second directional Fréchet derivative of `replicaOverlapMgf` along coordinate basis vectors
$e_{\tau_1}, e_{\tau_2}$. -/
theorem second_fderiv_replicaOverlapMgf_single {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ)
    (x : (Fin N → Bool) → ℝ) (τ₁ τ₂ : Fin N → Bool) :
    fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η)) x
        (Pi.single τ₁ 1) (Pi.single τ₂ 1) =
      2 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
        mskOverlapWeight Δ2 lam species q η τ₁ τ₂ +
      (if τ₁ = τ₂ then 2 * replicaWeight h x τ₁ *
        ∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η τ₁ σ₂ else 0) -
      4 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
        (∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η τ₁ σ₂) -
      4 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
        (∑ σ₁ : Fin N → Bool, replicaWeight h x σ₁ *
          mskOverlapWeight Δ2 lam species q η σ₁ τ₂) -
      (if τ₁ = τ₂ then 2 * replicaWeight h x τ₁ *
        replicaOverlapMgf Δ2 lam species q h η x else 0) +
      6 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
        replicaOverlapMgf Δ2 lam species q h η x := by
  let F := replicaOverlapMgf Δ2 lam species q h η
  have hcd := contDiff_replicaOverlapMgf Δ2 lam species q h η
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ F) := hcd.fderiv_right (by norm_num)
  have hd1_raw := ((hcd1.differentiable (by norm_num) x).hasFDerivAt).clm_apply
    (hasFDerivAt_const (Pi.single τ₂ (1 : ℝ)) x)
  have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ F y (Pi.single τ₂ 1))
      ((fderiv ℝ (fderiv ℝ F) x).flip (Pi.single τ₂ 1)) x := by
    refine hd1_raw.congr_fderiv ?_
    ext v; simp
  have hrew : (fun y ↦ fderiv ℝ F y (Pi.single τ₂ 1)) =
      fun y ↦ 2 * replicaWeight h y τ₂ *
        ((∑ σ₂ : Fin N → Bool,
          replicaWeight h y σ₂ * mskOverlapWeight Δ2 lam species q η τ₂ σ₂) - F y) := by
    ext y; exact fderiv_replicaOverlapMgf_single Δ2 lam species q h η y τ₂
  have hw_dir : ∀ σ : Fin N → Bool,
      fderiv ℝ (fun y ↦ replicaWeight h y σ) x (Pi.single τ₁ 1) =
        replicaWeight h x σ * ((if σ = τ₁ then 1 else 0) - replicaWeight h x τ₁) := by
    intro σ
    rw [(hasFDerivAt_replicaWeight h σ x).fderiv]
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, coordProj,
      ContinuousLinearMap.proj_apply, sum_apply, smul_eq_mul,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    split_ifs <;> ring
  have hd_left : HasFDerivAt (fun y ↦ 2 * replicaWeight h y τ₂)
      ((2 : ℝ) • fderiv ℝ (fun y ↦ replicaWeight h y τ₂) x) x := by
    rw [(hasFDerivAt_replicaWeight h τ₂ x).fderiv]
    exact (hasFDerivAt_replicaWeight h τ₂ x).const_mul 2
  have hd_sum_term : ∀ σ₂ : Fin N → Bool,
      HasFDerivAt (fun y ↦ replicaWeight h y σ₂ * mskOverlapWeight Δ2 lam species q η τ₂ σ₂)
        (mskOverlapWeight Δ2 lam species q η τ₂ σ₂ •
          fderiv ℝ (fun y ↦ replicaWeight h y σ₂) x) x := by
    intro σ₂
    rw [(hasFDerivAt_replicaWeight h σ₂ x).fderiv]
    simpa [mul_comm] using
      (hasFDerivAt_replicaWeight h σ₂ x).mul_const
        (mskOverlapWeight Δ2 lam species q η τ₂ σ₂)
  have hd_sum : HasFDerivAt
      (fun y ↦ ∑ σ₂ : Fin N → Bool,
        replicaWeight h y σ₂ * mskOverlapWeight Δ2 lam species q η τ₂ σ₂)
      (∑ σ₂ : Fin N → Bool,
        mskOverlapWeight Δ2 lam species q η τ₂ σ₂ •
          fderiv ℝ (fun y ↦ replicaWeight h y σ₂) x) x :=
    HasFDerivAt.fun_sum fun σ₂ _ ↦ hd_sum_term σ₂
  have hd_right : HasFDerivAt
      (fun y ↦ (∑ σ₂ : Fin N → Bool,
        replicaWeight h y σ₂ * mskOverlapWeight Δ2 lam species q η τ₂ σ₂) - F y)
      ((∑ σ₂ : Fin N → Bool,
        mskOverlapWeight Δ2 lam species q η τ₂ σ₂ •
          fderiv ℝ (fun y ↦ replicaWeight h y σ₂) x) - fderiv ℝ F x) x :=
    HasFDerivAt.sub hd_sum ((hcd.differentiable (by norm_num) x).hasFDerivAt)
  have hd_prod := hd_left.mul hd_right
  rw [hrew] at hd1
  have heq_fderiv := hd1.unique hd_prod
  have heval := congrArg (fun L ↦ L (Pi.single τ₁ 1)) heq_fderiv
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, sub_apply, sum_apply,
    smul_eq_mul, hw_dir] at heval
  rw [fderiv_replicaOverlapMgf_single] at heval
  have hsum_split :
      (∑ σ₂ : Fin N → Bool,
        mskOverlapWeight Δ2 lam species q η τ₂ σ₂ *
          (replicaWeight h x σ₂ * ((if σ₂ = τ₁ then 1 else 0) - replicaWeight h x τ₁))) =
      replicaWeight h x τ₁ * mskOverlapWeight Δ2 lam species q η τ₂ τ₁ -
      replicaWeight h x τ₁ *
        ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₂ * mskOverlapWeight Δ2 lam species q η τ₂ σ₂ := by
    have hterm : ∀ σ₂ : Fin N → Bool,
        mskOverlapWeight Δ2 lam species q η τ₂ σ₂ *
          (replicaWeight h x σ₂ * ((if σ₂ = τ₁ then 1 else 0) - replicaWeight h x τ₁)) =
        (if σ₂ = τ₁ then replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η τ₂ σ₂ else 0) -
        replicaWeight h x τ₁ * (replicaWeight h x σ₂ *
          mskOverlapWeight Δ2 lam species q η τ₂ σ₂) := fun σ₂ ↦ by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte, ← Finset.mul_sum]
  rw [hsum_split] at heval
  change fderiv ℝ (fderiv ℝ F) x (Pi.single τ₁ 1) (Pi.single τ₂ 1) = _
  rw [heval]
  dsimp only [F]
  simp only [mskOverlapWeight, speciesOverlap_comm]
  by_cases h12 : τ₁ = τ₂
  · subst h12; simp; ring
  · have h21 : τ₂ ≠ τ₁ := Ne.symm h12
    simp [h12, h21]; ring

private lemma single_le_sum_univ {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (a : α) : f a ≤ ∑ b : α, f b :=
  Finset.single_le_sum (fun b _ ↦ hf b) (Finset.mem_univ a)

/-- Uniform $C^2$ bounds on `replicaOverlapMgf` and its first two Fréchet derivatives. -/
theorem replicaOverlapMgf_bound_and_deriv_bounds {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : (Fin N → Bool) → ℝ,
      ‖replicaOverlapMgf Δ2 lam species q h η x‖ ≤ M ∧
      ‖fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η) x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η)) x‖ ≤ M := by
  let Wmax : ℝ := ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
    mskOverlapWeight Δ2 lam species q η σ₁ σ₂
  have hWmax_pos : 0 < Wmax :=
    Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hW_le : ∀ σ₁ σ₂ : Fin N → Bool,
      mskOverlapWeight Δ2 lam species q η σ₁ σ₂ ≤ Wmax := fun σ₁ σ₂ ↦
    (single_le_sum_univ (mskOverlapWeight Δ2 lam species q η σ₁)
      (fun _ ↦ (Real.exp_pos _).le) σ₂).trans
      (single_le_sum_univ
        (fun σ : Fin N → Bool ↦ ∑ τ : Fin N → Bool, mskOverlapWeight Δ2 lam species q η σ τ)
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) σ₁)
  let cardB : ℝ := (2 : ℝ) ^ N
  have hcardB_nn : 0 ≤ cardB := by positivity
  have h1_le_sq : 1 ≤ (cardB + 1) ^ 2 := by nlinarith
  have hW_le_M : Wmax ≤ 100 * (cardB + 1) ^ 2 * Wmax + 1 := by nlinarith
  refine ⟨100 * (cardB + 1) ^ 2 * Wmax + 1, by positivity, fun x ↦ ?_⟩
  have hw_le1 : ∀ σ : Fin N → Bool, replicaWeight h x σ ≤ 1 := by
    intro σ
    calc replicaWeight h x σ
        ≤ ∑ τ : Fin N → Bool, replicaWeight h x τ :=
          Finset.single_le_sum (fun τ _ ↦ (replicaWeight_pos h x τ).le) (Finset.mem_univ σ)
      _ = 1 := sum_replicaWeight h x
  have h0_val : replicaOverlapMgf Δ2 lam species q h η x ≤ Wmax := by
    dsimp only [replicaOverlapMgf]
    calc ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η σ₁ σ₂
        ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            replicaWeight h x σ₁ * replicaWeight h x σ₂ * Wmax :=
          Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦
            mul_le_mul_of_nonneg_left (hW_le σ₁ σ₂)
              (mul_nonneg (replicaWeight_pos h x σ₁).le (replicaWeight_pos h x σ₂).le)
      _ = Wmax := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_replicaWeight]; ring
  have h0_nn : 0 ≤ replicaOverlapMgf Δ2 lam species q h η x := by
    dsimp only [replicaOverlapMgf]
    exact Finset.sum_nonneg fun σ₁ _ ↦ Finset.sum_nonneg fun σ₂ _ ↦
      mul_nonneg (mul_nonneg (replicaWeight_pos h x σ₁).le (replicaWeight_pos h x σ₂).le)
        (Real.exp_pos _).le
  have h0 : ‖replicaOverlapMgf Δ2 lam species q h η x‖ ≤
      100 * (cardB + 1) ^ 2 * Wmax + 1 := by
    rw [Real.norm_of_nonneg h0_nn]
    exact h0_val.trans hW_le_M
  have h1 : ‖fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η) x‖ ≤
      100 * (cardB + 1) ^ 2 * Wmax + 1 := by
    rw [(hasFDerivAt_replicaOverlapMgf Δ2 lam species q h η x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv_coord : ∀ τ : Fin N → Bool, |v τ| ≤ ‖v‖ := fun τ ↦ norm_le_pi_norm v τ
    simp only [sum_apply, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          (replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η σ₁ σ₂) *
            (v σ₁ + v σ₂ - 2 * ∑ τ : Fin N → Bool, v τ * replicaWeight h x τ)|
        ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            |(replicaWeight h x σ₁ * replicaWeight h x σ₂ *
              mskOverlapWeight Δ2 lam species q η σ₁ σ₂) *
              (v σ₁ + v σ₂ - 2 * ∑ τ : Fin N → Bool, v τ * replicaWeight h x τ)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            (replicaWeight h x σ₁ * replicaWeight h x σ₂ * Wmax) * (4 * ‖v‖) := by
          refine Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_
          rw [abs_mul]
          have hc_nn : 0 ≤ replicaWeight h x σ₁ * replicaWeight h x σ₂ *
              mskOverlapWeight Δ2 lam species q η σ₁ σ₂ :=
            mul_nonneg (mul_nonneg (replicaWeight_pos h x σ₁).le
              (replicaWeight_pos h x σ₂).le) (Real.exp_pos _).le
          rw [abs_of_nonneg hc_nn]
          have hdiff_le : |v σ₁ + v σ₂ - 2 * ∑ τ : Fin N → Bool, v τ * replicaWeight h x τ| ≤
              4 * ‖v‖ := by
            calc |v σ₁ + v σ₂ - 2 * ∑ τ : Fin N → Bool, v τ * replicaWeight h x τ|
                ≤ |v σ₁ + v σ₂| + |2 * ∑ τ : Fin N → Bool, v τ * replicaWeight h x τ| :=
                  abs_sub _ _
              _ ≤ (|v σ₁| + |v σ₂|) + 2 * ∑ τ : Fin N → Bool, |v τ * replicaWeight h x τ| := by
                  rw [abs_mul, Nat.abs_ofNat]
                  exact add_le_add (abs_add_le _ _)
                    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num))
              _ ≤ (‖v‖ + ‖v‖) + 2 * ∑ τ : Fin N → Bool, ‖v‖ * replicaWeight h x τ := by
                  refine add_le_add (add_le_add (hv_coord σ₁) (hv_coord σ₂))
                    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ ?_) (by norm_num))
                  rw [abs_mul, abs_of_nonneg (replicaWeight_pos h x τ).le]
                  exact mul_le_mul_of_nonneg_right (hv_coord τ) (replicaWeight_pos h x τ).le
              _ = 4 * ‖v‖ := by
                  rw [← Finset.mul_sum, sum_replicaWeight]; ring
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hW_le σ₁ σ₂)
              (mul_nonneg (replicaWeight_pos h x σ₁).le (replicaWeight_pos h x σ₂).le))
            hdiff_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg (replicaWeight_pos h x σ₁).le
              (replicaWeight_pos h x σ₂).le) hWmax_pos.le)
      _ = 4 * Wmax * ‖v‖ := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_replicaWeight]; ring
      _ ≤ (100 * (cardB + 1) ^ 2 * Wmax + 1) * ‖v‖ := by
          have : 4 * Wmax ≤ 100 * (cardB + 1) ^ 2 * Wmax + 1 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg v)
  have h2 : ‖fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η)) x‖ ≤
      100 * (cardB + 1) ^ 2 * Wmax + 1 := by
    let B := fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η)) x
    have hprod3 : ∀ a b c : ℝ,
        0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ Wmax → a * b * c ≤ Wmax := by
      intro a b c ha ha1 hb hb1 hc hcW
      calc a * b * c ≤ 1 * 1 * Wmax :=
            mul_le_mul (mul_le_mul ha1 hb1 hb zero_le_one) hcW hc (by positivity)
        _ = Wmax := by ring
    have hB_entry : ∀ τ₁ τ₂ : Fin N → Bool, |B (Pi.single τ₁ 1) (Pi.single τ₂ 1)| ≤ 30 * Wmax := by
      intro τ₁ τ₂
      dsimp only [B]
      rw [second_fderiv_replicaOverlapMgf_single]
      have hw1 := (replicaWeight_pos h x τ₁).le
      have hw2 := (replicaWeight_pos h x τ₂).le
      have hw1_le := hw_le1 τ₁
      have hw2_le := hw_le1 τ₂
      have hS1_nn : 0 ≤ ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₂ * mskOverlapWeight Δ2 lam species q η τ₁ σ₂ :=
        Finset.sum_nonneg fun σ₂ _ ↦ mul_nonneg (replicaWeight_pos h x σ₂).le (Real.exp_pos _).le
      have hS1_le : (∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₂ * mskOverlapWeight Δ2 lam species q η τ₁ σ₂) ≤ Wmax := by
        calc ∑ σ₂ : Fin N → Bool,
              replicaWeight h x σ₂ * mskOverlapWeight Δ2 lam species q η τ₁ σ₂
            ≤ ∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ * Wmax :=
              Finset.sum_le_sum fun σ₂ _ ↦
                mul_le_mul_of_nonneg_left (hW_le τ₁ σ₂) (replicaWeight_pos h x σ₂).le
          _ = Wmax := by rw [← Finset.sum_mul, sum_replicaWeight, one_mul]
      have hS2_nn : 0 ≤ ∑ σ₁ : Fin N → Bool,
          replicaWeight h x σ₁ * mskOverlapWeight Δ2 lam species q η σ₁ τ₂ :=
        Finset.sum_nonneg fun σ₁ _ ↦ mul_nonneg (replicaWeight_pos h x σ₁).le (Real.exp_pos _).le
      have hS2_le : (∑ σ₁ : Fin N → Bool,
          replicaWeight h x σ₁ * mskOverlapWeight Δ2 lam species q η σ₁ τ₂) ≤ Wmax := by
        calc ∑ σ₁ : Fin N → Bool,
              replicaWeight h x σ₁ * mskOverlapWeight Δ2 lam species q η σ₁ τ₂
            ≤ ∑ σ₁ : Fin N → Bool, replicaWeight h x σ₁ * Wmax :=
              Finset.sum_le_sum fun σ₁ _ ↦
                mul_le_mul_of_nonneg_left (hW_le σ₁ τ₂) (replicaWeight_pos h x σ₁).le
          _ = Wmax := by rw [← Finset.sum_mul, sum_replicaWeight, one_mul]
      have hp1 : replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          mskOverlapWeight Δ2 lam species q η τ₁ τ₂ ≤ Wmax :=
        hprod3 _ _ _ hw1 hw1_le hw2 hw2_le (Real.exp_pos _).le (hW_le τ₁ τ₂)
      have hp3 : replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          (∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η τ₁ σ₂) ≤ Wmax :=
        hprod3 _ _ _ hw1 hw1_le hw2 hw2_le hS1_nn hS1_le
      have hp4 : replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          (∑ σ₁ : Fin N → Bool, replicaWeight h x σ₁ *
            mskOverlapWeight Δ2 lam species q η σ₁ τ₂) ≤ Wmax :=
        hprod3 _ _ _ hw1 hw1_le hw2 hw2_le hS2_nn hS2_le
      have hp6 : replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          replicaOverlapMgf Δ2 lam species q h η x ≤ Wmax :=
        hprod3 _ _ _ hw1 hw1_le hw2 hw2_le h0_nn h0_val
      have ht1 : 0 ≤ 2 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          mskOverlapWeight Δ2 lam species q η τ₁ τ₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw1) hw2) (Real.exp_pos _).le
      have ht1_le : 2 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          mskOverlapWeight Δ2 lam species q η τ₁ τ₂ ≤ 2 * Wmax := by linarith
      have ht2 : 0 ≤ (if τ₁ = τ₂ then 2 * replicaWeight h x τ₁ *
          ∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η τ₁ σ₂ else 0) := by
        split_ifs <;> positivity
      have ht2_le : (if τ₁ = τ₂ then 2 * replicaWeight h x τ₁ *
          ∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η τ₁ σ₂ else 0) ≤ 2 * Wmax := by
        split_ifs <;> nlinarith
      have ht3 : 0 ≤ 4 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          (∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η τ₁ σ₂) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw1) hw2) hS1_nn
      have ht3_le : 4 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          (∑ σ₂ : Fin N → Bool, replicaWeight h x σ₂ *
            mskOverlapWeight Δ2 lam species q η τ₁ σ₂) ≤ 4 * Wmax := by linarith
      have ht4 : 0 ≤ 4 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          (∑ σ₁ : Fin N → Bool, replicaWeight h x σ₁ *
            mskOverlapWeight Δ2 lam species q η σ₁ τ₂) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw1) hw2) hS2_nn
      have ht4_le : 4 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          (∑ σ₁ : Fin N → Bool, replicaWeight h x σ₁ *
            mskOverlapWeight Δ2 lam species q η σ₁ τ₂) ≤ 4 * Wmax := by linarith
      have ht5 : 0 ≤ (if τ₁ = τ₂ then 2 * replicaWeight h x τ₁ *
          replicaOverlapMgf Δ2 lam species q h η x else 0) := by
        split_ifs <;> positivity
      have ht5_le : (if τ₁ = τ₂ then 2 * replicaWeight h x τ₁ *
          replicaOverlapMgf Δ2 lam species q h η x else 0) ≤ 2 * Wmax := by
        split_ifs <;> nlinarith
      have ht6 : 0 ≤ 6 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          replicaOverlapMgf Δ2 lam species q h η x :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw1) hw2) h0_nn
      have ht6_le : 6 * replicaWeight h x τ₁ * replicaWeight h x τ₂ *
          replicaOverlapMgf Δ2 lam species q h η x ≤ 6 * Wmax := by linarith
      rw [abs_le]
      constructor <;> linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hu_decomp : u = ∑ τ₁ : Fin N → Bool, u τ₁ • Pi.single τ₁ (1 : ℝ) := by
      ext σ; simp [Pi.single_apply]
    have hv_decomp : v = ∑ τ₂ : Fin N → Bool, v τ₂ • Pi.single τ₂ (1 : ℝ) := by
      ext σ; simp [Pi.single_apply]
    have hB_uv : B u v = ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
        u τ₁ * v τ₂ * B (Pi.single τ₁ 1) (Pi.single τ₂ 1) := by
      conv_lhs => rw [hu_decomp, hv_decomp]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ by ring
    rw [Real.norm_eq_abs, hB_uv]
    calc |∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
          u τ₁ * v τ₂ * B (Pi.single τ₁ 1) (Pi.single τ₂ 1)|
        ≤ ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
            |u τ₁ * v τ₂ * B (Pi.single τ₁ 1) (Pi.single τ₂ 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _τ₁ : Fin N → Bool, ∑ _τ₂ : Fin N → Bool,
            ‖u‖ * ‖v‖ * (30 * Wmax) := by
          refine Finset.sum_le_sum fun τ₁ _ ↦ Finset.sum_le_sum fun τ₂ _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (norm_le_pi_norm u τ₁) (norm_le_pi_norm v τ₂)
            (abs_nonneg _) (norm_nonneg u)) (hB_entry τ₁ τ₂) (abs_nonneg _) (by positivity)
      _ = 30 * cardB ^ 2 * Wmax * ‖u‖ * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, cardB, nsmul_eq_mul]
          ring
      _ ≤ (100 * (cardB + 1) ^ 2 * Wmax + 1) * ‖u‖ * ‖v‖ := by
          have hcoeff : 30 * cardB ^ 2 * Wmax ≤ 100 * (cardB + 1) ^ 2 * Wmax + 1 := by nlinarith
          have huv_nn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
          calc 30 * cardB ^ 2 * Wmax * ‖u‖ * ‖v‖
              = (30 * cardB ^ 2 * Wmax) * (‖u‖ * ‖v‖) := by ring
            _ ≤ (100 * (cardB + 1) ^ 2 * Wmax + 1) * (‖u‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_right hcoeff huv_nn
            _ = (100 * (cardB + 1) ^ 2 * Wmax + 1) * ‖u‖ * ‖v‖ := by ring
  exact ⟨h0, h1, h2⟩

end ReplicaSmartPathAndTheorem17

end Papers.arxiv_2308_09099
