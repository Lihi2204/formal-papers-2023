module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias J. Ehrhardt and Lindon Roberts, "Analyzing Inexact Hypergradients for Bilevel Learning",
arXiv:2301.04764 (revised2), https://arxiv.org/abs/2301.04764. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/
public import Papers.arxiv_2301_04764.SpecializedRates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 5.1 Non-Diagonal Least-Squares Witness and Source Discrepancy Counterexamples

Formalization of the Section 5.1 linear least-squares example and compiled-source discrepancies
counterexamples for Matthias J. Ehrhardt and Lindon Roberts, *Analyzing Inexact Hypergradients for
Bilevel Learning* (`arXiv:2301.04764`, revised2).

## Main declarations

- **Section 5.1 non-diagonal linear least-squares joint non-vacuity witness
  (`Papers.«arxiv-2301.04764»`)**:
  - `sec51_least_squares_witness`.
- **Source discrepancy counterexamples on `Papers.«arxiv-2301.04764»` carriers**:
  - `errata_ass_smoothness_continuity_only_counterexample` (`\label{ass_smoothness}`),
  - `errata_hb_nonquadratic_threeCycle_counterexample` (`\label{eq_hb_convergence_1}`),
  - `errata_iadHb_boundary_stepsize_counterexample` (`\label{thm_inexact_ad_orig}` part 2).

## Source correspondence

From `main_arxiv_revised2.tex`:
- Section 5.1 `\label{sec_numerics_quadratic}` (lines 1007–1025): `sec51_least_squares_witness`.
- Section 2 `\label{ass_smoothness}` (lines 220–228):
  `errata_ass_smoothness_continuity_only_counterexample`.
- Section 4.2 `\label{eq_hb_convergence_1}` (lines 772–775):
  `errata_hb_nonquadratic_threeCycle_counterexample`.
- Section 2.2 `\label{thm_inexact_ad_orig}` (line 446):
  `errata_iadHb_boundary_stepsize_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_04764

/-! ### Least-Squares Calculus Helpers -/

section Helpers

private lemma transpose_mulVec_inner {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma toEuclideanLin_mul_rect {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (N : Matrix (Fin k) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    M.toEuclideanLin (N.toEuclideanLin v) = (M * N).toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma hasGradientAt_norm_sq_matrix_sub {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun z ↦ ‖M.toEuclideanLin z - c‖ ^ 2)
      ((2 : ℝ) • Mᵀ.toEuclideanLin (M.toEuclideanLin y - c)) y := by
  let T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun z ↦ ‖M.toEuclideanLin z - c‖ ^ 2)
      ((2 • innerSL ℝ (T y - c)) ∘L T) y :=
    ((T.hasFDerivAt (x := y)).sub_const c).norm_sq
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    LinearMap.coe_toContinuousLinearMap',
    transpose_mulVec_inner M (M.toEuclideanLin y - c) v, T]

private lemma gradient_norm_sq_matrix_sub {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin k)) :
    gradient (fun z ↦ ‖M.toEuclideanLin z - c‖ ^ 2) y =
      (2 : ℝ) • Mᵀ.toEuclideanLin (M.toEuclideanLin y - c) :=
  (hasGradientAt_norm_sq_matrix_sub M c y).gradient

private lemma contDiff_norm_sq_matrix_sub {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖M.toEuclideanLin z - c‖ ^ 2) :=
  ((M.toEuclideanLin.toContinuousLinearMap.contDiff.sub contDiff_const).norm_sq ℝ)

private lemma gradY_leastSquares {m d n : ℕ} (A₂ : Matrix (Fin m) (Fin d) ℝ)
    (A₃ : Matrix (Fin m) (Fin n) ℝ) (b₂ : EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    gradY (fun z s ↦ ‖A₂.toEuclideanLin z + A₃.toEuclideanLin s - b₂‖ ^ 2) t y =
      ((2 : ℝ) • (A₂ᵀ * A₂)).toEuclideanLin y +
        ((2 : ℝ) • (A₂ᵀ * A₃)).toEuclideanLin t - (2 : ℝ) • A₂ᵀ.toEuclideanLin b₂ := by
  have heq : (fun z ↦ ‖A₂.toEuclideanLin z + A₃.toEuclideanLin t - b₂‖ ^ 2) =
      fun z ↦ ‖A₂.toEuclideanLin z - (b₂ - A₃.toEuclideanLin t)‖ ^ 2 := by
    ext z; simp only [sub_sub_eq_add_sub]
  rw [gradY_def, heq, gradient_norm_sq_matrix_sub A₂ (b₂ - A₃.toEuclideanLin t) y]
  have h1 : A₂.toEuclideanLin y - (b₂ - A₃.toEuclideanLin t) =
      A₂.toEuclideanLin y + A₃.toEuclideanLin t - b₂ := by abel
  rw [h1, map_sub, map_add, smul_sub, smul_add, toEuclideanLin_mul_rect, toEuclideanLin_mul_rect,
    map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]

private lemma hessYY_leastSquares {m d n : ℕ} (A₂ : Matrix (Fin m) (Fin d) ℝ)
    (A₃ : Matrix (Fin m) (Fin n) ℝ) (b₂ : EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    hessYY (fun z s ↦ ‖A₂.toEuclideanLin z + A₃.toEuclideanLin s - b₂‖ ^ 2) t y =
      (2 : ℝ) • (A₂ᵀ * A₂) := by
  let H := (2 : ℝ) • (A₂ᵀ * A₂)
  let c₀ := ((2 : ℝ) • (A₂ᵀ * A₃)).toEuclideanLin t - (2 : ℝ) • A₂ᵀ.toEuclideanLin b₂
  have hfd : HasFDerivAt
      (gradY (fun z s ↦ ‖A₂.toEuclideanLin z + A₃.toEuclideanLin s - b₂‖ ^ 2) t)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H) y := by
    have hlin := ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) H).hasFDerivAt (x := y)).add_const
      c₀
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    dsimp only [H, c₀]
    rw [gradY_leastSquares, Matrix.toEuclideanCLM_apply]
    abel
  rw [hessYY_def, hfd.fderiv, StarAlgEquiv.symm_apply_apply]

private lemma jacYTheta_leastSquares {m d n : ℕ} (A₂ : Matrix (Fin m) (Fin d) ℝ)
    (A₃ : Matrix (Fin m) (Fin n) ℝ) (b₂ : EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin d)) :
    jacYTheta (fun z s ↦ ‖A₂.toEuclideanLin z + A₃.toEuclideanLin s - b₂‖ ^ 2) t y =
      (2 : ℝ) • (A₂ᵀ * A₃) := by
  let B := (2 : ℝ) • (A₂ᵀ * A₃)
  let c := B.toEuclideanLin.toContinuousLinearMap
  have hfd : HasFDerivAt
      (fun s ↦ gradY (fun z u ↦ ‖A₂.toEuclideanLin z + A₃.toEuclideanLin u - b₂‖ ^ 2) s y)
      c t := by
    have hlin := ((hasFDerivAt_const (((2 : ℝ) • (A₂ᵀ * A₂)).toEuclideanLin y) t).add
      c.hasFDerivAt).sub_const ((2 : ℝ) • A₂ᵀ.toEuclideanLin b₂)
    refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_fderiv ?_
    · rw [gradY_leastSquares]; rfl
    · ext v; simp [c]
  ext j k
  rw [jacYTheta_apply, hfd.fderiv]
  change (B.toEuclideanLin (EuclideanSpace.single k 1)) j = B j k
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

private lemma gradY_eq_of_hasFDerivAt_fin1
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {t y u : EuclideanSpace ℝ (Fin 1)} {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ}
    (hfd : HasFDerivAt (fun z ↦ g z t) L y) (hL : ∀ v, L v = ⟪u, v⟫_ℝ) :
    gradY g t y = u := by
  have hL' : L = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) u :=
    ContinuousLinearMap.ext fun v ↦ (hL v).trans (InnerProductSpace.toDual_apply_apply).symm
  rw [gradY_def]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hL')).gradient

private lemma hessYY_eq_of_hasFDerivAt_fin1
    {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {θ y : EuclideanSpace ℝ (Fin 1)} {A : Matrix (Fin 1) (Fin 1) ℝ}
    (hfd : HasFDerivAt (gradY g θ) (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) A) y) :
    hessYY g θ y = A := by
  rw [hessYY_def, hfd.fderiv, StarAlgEquiv.symm_apply_apply]

private lemma loewner_fin1_scalar_bounds {μ L a : ℝ} (hlo : μ ≤ a) (hhi : a ≤ L) :
    μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ Matrix.diagonal (fun _ ↦ a) ∧
      Matrix.diagonal (fun _ ↦ a) ≤ L • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, show Matrix.diagonal (fun _ : Fin 1 ↦ a) -
        μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ a - μ) by
      ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosSemidef.diagonal fun _ ↦ sub_nonneg.mpr hlo
  · rw [Matrix.le_iff, show L • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        Matrix.diagonal (fun _ ↦ a) = Matrix.diagonal (fun _ ↦ L - a) by
      ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosSemidef.diagonal fun _ ↦ sub_nonneg.mpr hhi

private lemma fin1_single_zero_one_apply :
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
  simp [EuclideanSpace.single]

private lemma shift_sq_half_calculus (c : EuclideanSpace ℝ (Fin 1) → ℝ) :
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y t ↦ (y 0) ^ 2 / 2 - c t * (y 0)
    (∀ t y, gradY g t y = y - EuclideanSpace.single 0 (c t)) ∧
      (∀ t y, hessYY g t y = 1) ∧
      (∀ t, LowerSmoothStrongConvex g t 1 1) ∧
      (∀ t, lowerMin g t = EuclideanSpace.single 0 (c t)) := by
  intro g
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hgradY : ∀ t y, gradY g t y = y - EuclideanSpace.single 0 (c t) := fun t y ↦ by
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) p0 y := p0.hasFDerivAt
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2 / 2)
        ((y 0) • p0) y := by
      have hmul := ((h0.fun_mul h0).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ show (z 0) ^ 2 / 2 = 2⁻¹ * (z 0 * z 0) by ring)
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, add_apply, smul_eq_mul, p0]
      ring
    have hfd := hsq.sub (h0.const_mul (c t))
    refine gradY_eq_of_hasFDerivAt_fin1 hfd fun v ↦ ?_
    have hs : (EuclideanSpace.single (0 : Fin 1) (c t)) 0 = c t := by
      simp [EuclideanSpace.single]
    simp only [sub_apply, smul_apply, smul_eq_mul, p0, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_one, PiLp.sub_apply]
    change y 0 * v 0 - c t * v 0 = v 0 * (y 0 - (EuclideanSpace.single (0 : Fin 1) (c t)) 0)
    rw [hs]; ring
  have hhess : ∀ t y, hessYY g t y = 1 := fun t y ↦ by
    refine hessYY_eq_of_hasFDerivAt_fin1 ?_
    rw [show gradY g t = fun z ↦ z - EuclideanSpace.single 0 (c t) from funext (hgradY t)]
    have h1 : Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [map_one, ContinuousLinearMap.one_def]
    rw [h1]
    exact (hasFDerivAt_id y).sub_const _
  have hlsc : ∀ t, LowerSmoothStrongConvex g t 1 1 := fun t ↦ by
    refine ⟨zero_lt_one, le_rfl, ?_, fun y ↦ by rw [hhess t y, one_smul]; exact ⟨le_rfl, le_rfl⟩⟩
    have h0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      p0.contDiff.of_le le_top
    simpa only [g, sq] using ((h0.mul h0).div_const 2).sub (contDiff_const.mul h0)
  have hmin : ∀ t, lowerMin g t = EuclideanSpace.single 0 (c t) := fun t ↦
    ((hlsc t).eq_lowerMin_of_gradY_eq_zero (by rw [hgradY, sub_self])).symm
  exact ⟨hgradY, hhess, hlsc, hmin⟩

end Helpers

/-! ### Section 5.1 Non-Diagonal Linear Least-Squares Joint Non-Vacuity Witness -/

section Sec51Witness

private lemma sec51_hess_eq (A₂ : Matrix (Fin 3) (Fin 2) ℝ)
    (hA₂ : A₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 0 | 2, 1 => 1) :
    (2 : ℝ) • (A₂ᵀ * A₂) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 4 := by
  subst hA₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num

private lemma sec51_jac_eq (A₂ A₃ : Matrix (Fin 3) (Fin 2) ℝ)
    (hA₂ : A₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 0 | 2, 1 => 1)
    (hA₃ : A₃ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2 | 2, 0 => 1 | 2, 1 => 0) :
    (2 : ℝ) • (A₂ᵀ * A₃) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => 4 | 1, 0 => 2 | 1, 1 => 4 := by
  subst hA₂ hA₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num

private lemma sec51_loewner (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 4) :
    (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ H ∧
      H ≤ (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  subst hH
  have hHerm : (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (4 : ℝ) | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 4).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hHerm2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hHerm6 : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hHerm.sub hHerm2) fun v ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.mulVec, Fin.isValue, Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq]
    nlinarith [sq_nonneg (v 0 + v 1)]
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hHerm6.sub hHerm) fun v ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.mulVec, Fin.isValue, Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq]
    nlinarith [sq_nonneg (v 0 - v 1)]

/-- **Non-diagonal linear least-squares joint non-vacuity witness**: for the coupled
$3 \times 2$ linear least-squares bilevel problem $f(x) = \|A_1 x - b_1\|^2$ and
$g(x, \theta) = \|A_2 x + A_3 \theta - b_2\|^2$ evaluated at $\theta = (1, 1)$, establishes joint
regularity (`ParametricLowerSmoothStrongConvex` with $\mu = 2$, $L = 6$,
`LowerJacobianLipschitz` with $L_A = L_B = 0$, `UpperGradLipschitz` with $L_{\nabla f} = 6$),
non-diagonal Hessian (`hessYY g θ (lowerMin g θ) 0 1 = 2`), nontrivial coupling and solutions
(`jacYTheta ≠ 0`, `lowerMin ≠ 0`, `exactHypergrad ≠ 0`), strictly positive residuals and error terms
for `aposteriori_hypergrad_bound` at finite-step iterates, exact IAD/IFT equivalences for both
IAD+GD and IAD+HB at $K = 2$, and both the Chebyshev bound and finite termination for `cgIterate`
at $k = 2$. -/
theorem sec51_least_squares_witness :
    let A₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 0 | 2, 1 => 1
    let A₂ := A₁
    let A₃ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2 | 2, 0 => 1 | 2, 1 => 0
    let b₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 2]
    let b₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 5, 1]
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖A₁.toEuclideanLin x - b₁‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x t ↦ ‖A₂.toEuclideanLin x + A₃.toEuclideanLin t - b₂‖ ^ 2
    let xtilde := lowerGdIter g θ (1 / 4) 0 1
    let qtilde := quadGdIter f g θ xtilde (1 / 4) 1
    let xGd := lowerGdIter g θ (1 / 4) 0 2
    let xHb := lowerHbIter g θ (1 / 4) (1 / 16) 0 0 2
    ParametricLowerSmoothStrongConvex g (fun _ ↦ 2) (fun _ ↦ 6) ∧
      LowerJacobianLipschitz g θ 0 0 ∧
      UpperGradLipschitz f 6 ∧
      hessYY g θ (lowerMin g θ) 0 1 = 2 ∧
      jacYTheta g θ (lowerMin g θ) ≠ 0 ∧
      lowerMin g θ ≠ 0 ∧
      exactHypergrad f g θ ≠ 0 ∧
      0 < ‖gradY g θ xtilde‖ / 2 ∧
      0 < ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ ∧
      0 < ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ∧
      (let epsT := ‖gradY g θ xtilde‖ / 2
       let deltaT := ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖
       0 < errCoeff f g θ (0 / 2 ^ 2) 0 6 2 xtilde * epsT ∧
         0 < (‖jacYTheta g θ xtilde‖ / 2) * deltaT ∧
         ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ ≤
           errCoeff f g θ (0 / 2 ^ 2) 0 6 2 xtilde * epsT +
             (‖jacYTheta g θ xtilde‖ / 2) * deltaT + (0 * 6 / 2) * epsT ^ 2) ∧
      iadGdEstimate f g θ xGd (1 / 4) 2 =
        iftEstimate g θ xGd (quadGdIter f g θ xGd (1 / 4) 2) ∧
      iadGdEstimate f g θ xGd (1 / 4) 2 ≠ 0 ∧
      iadHbEstimate f g θ xHb (1 / 4) (1 / 16) 2 =
        iftEstimate g θ xHb (quadHbIter f g θ xHb (1 / 4) (1 / 16) 2) ∧
      iadHbEstimate f g θ xHb (1 / 4) (1 / 16) 2 ≠ 0 ∧
      ‖(hessYY g θ xtilde).toEuclideanLin
          ((hessYY g θ xtilde).cgIterate (gradient f xtilde) 0 2) - gradient f xtilde‖ ≤
        2 * (6 / 2 : ℝ) ^ ((3 : ℝ) / 2) *
          ((Real.sqrt 6 - Real.sqrt 2) / (Real.sqrt 6 + Real.sqrt 2)) ^ 2 *
          ‖gradient f xtilde‖ ∧
      ‖(hessYY g θ xtilde).toEuclideanLin
          ((hessYY g θ xtilde).cgIterate (gradient f xtilde) 0 2) - gradient f xtilde‖ = 0 := by
  intro A₁ A₂ A₃ b₁ b₂ θ f g xtilde qtilde xGd xHb
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 4
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 4 | 1, 0 => 2 | 1, 1 => 4
  have hH_eq : (2 : ℝ) • (A₂ᵀ * A₂) = H := sec51_hess_eq A₂ rfl
  have hB_eq : (2 : ℝ) • (A₂ᵀ * A₃) = B := sec51_jac_eq A₂ A₃ rfl rfl
  have hgradY : ∀ t y, gradY g t y =
      H.toEuclideanLin y + B.toEuclideanLin t - (2 : ℝ) • A₂ᵀ.toEuclideanLin b₂ :=
    fun t y ↦ by rw [gradY_leastSquares, hH_eq, hB_eq]
  have hhess : ∀ t y, hessYY g t y = H := fun t y ↦ by
    rw [hessYY_leastSquares, hH_eq]
  have hjac : ∀ t y, jacYTheta g t y = B := fun t y ↦ by
    rw [jacYTheta_leastSquares, hB_eq]
  have hloew := sec51_loewner H rfl
  have hparam : ParametricLowerSmoothStrongConvex g (fun _ ↦ 2) (fun _ ↦ 6) := by
    refine ⟨?_, fun t ↦ ⟨by norm_num, by norm_num, ?_, fun y ↦ ?_⟩⟩
    · have hfun : Function.uncurry
          (fun (t : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) ↦ gradY g t y) =
          fun p ↦ H.toEuclideanLin.toContinuousLinearMap p.2 +
            B.toEuclideanLin.toContinuousLinearMap p.1 - (2 : ℝ) • A₂ᵀ.toEuclideanLin b₂ := by
        ext ⟨t, y⟩ i
        simp [Function.uncurry, hgradY t y]
      rw [hfun]
      exact (((H.toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_snd).add
        (B.toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_fst)).sub contDiff_const)
    · have hfun : (fun x ↦ g x t) =
          fun x ↦ ‖A₂.toEuclideanLin x - (b₂ - A₃.toEuclideanLin t)‖ ^ 2 := by
        ext x; simp only [g, sub_sub_eq_add_sub]
      rw [hfun]
      exact contDiff_norm_sq_matrix_sub A₂ (b₂ - A₃.toEuclideanLin t)
    · rw [hhess t y]; exact hloew
  have hg : LowerSmoothStrongConvex g θ 2 6 := hparam.lower θ
  have hjac_lip : LowerJacobianLipschitz g θ 0 0 :=
    ⟨le_rfl, le_rfl, fun y₁ y₂ ↦ by simp [hhess], fun y₁ y₂ ↦ by simp [hjac]⟩
  have hf_grad : ∀ x, gradient f x = H.toEuclideanLin x - (2 : ℝ) • A₁ᵀ.toEuclideanLin b₁ :=
    fun x ↦ by
      rw [show f = fun z ↦ ‖A₁.toEuclideanLin z - b₁‖ ^ 2 from rfl,
        gradient_norm_sq_matrix_sub A₁ b₁ x, map_sub, smul_sub, toEuclideanLin_mul_rect,
        ← LinearMap.smul_apply, ← map_smul Matrix.toEuclideanLin (2 : ℝ) (A₁ᵀ * A₁)]
      change ((2 : ℝ) • (A₂ᵀ * A₂)).toEuclideanLin x - _ = _
      rw [hH_eq]
  have hf_upper : UpperGradLipschitz f 6 := by
    refine ⟨by norm_num, fun x ↦ (hasGradientAt_norm_sq_matrix_sub A₁ b₁ x).differentiableAt,
      fun x₁ x₂ ↦ ?_⟩
    have hdiff : gradient f x₁ - gradient f x₂ = H.toEuclideanLin (x₁ - x₂) := by
      rw [hf_grad x₁, hf_grad x₂, map_sub]; abel
    rw [hdiff]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, H, Matrix.of_apply, Fin.isValue]
    nlinarith [sq_nonneg ((x₁ - x₂) 0 - (x₁ - x₂) 1)]
  have hH_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      (H.toEuclideanLin v) 0 = 4 * v 0 + 2 * v 1 ∧
      (H.toEuclideanLin v) 1 = 2 * v 0 + 4 * v 1 := fun v ↦ by
    simp [H, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hB_T_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      (Bᵀ.toEuclideanLin v) 0 = 2 * v 0 + 2 * v 1 ∧
      (Bᵀ.toEuclideanLin v) 1 = 4 * v 0 + 4 * v 1 := fun v ↦ by
    simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hb₁_rhs : ((2 : ℝ) • A₁ᵀ.toEuclideanLin b₁) 0 = 2 ∧
      ((2 : ℝ) • A₁ᵀ.toEuclideanLin b₁) 1 = 4 := by
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
    simp [A₁, b₁]
    norm_num
  have hb₂_rhs : ((2 : ℝ) • A₂ᵀ.toEuclideanLin b₂ - B.toEuclideanLin θ) 0 = 6 ∧
      ((2 : ℝ) • A₂ᵀ.toEuclideanLin b₂ - B.toEuclideanLin θ) 1 = 6 := by
    have h1 : (A₂ᵀ.toEuclideanLin b₂) 0 = 6 ∧ (A₂ᵀ.toEuclideanLin b₂) 1 = 6 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.transpose_apply]
      simp [A₂, A₁, b₂]
      norm_num
    have h2 : (B.toEuclideanLin θ) 0 = 6 ∧ (B.toEuclideanLin θ) 1 = 6 := by
      simp only [B, θ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      constructor <;> norm_num
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1.1, h1.2, h2.1, h2.2]
    constructor <;> norm_num
  have hgradY_theta : ∀ y : EuclideanSpace ℝ (Fin 2),
      (gradY g θ y) 0 = 4 * y 0 + 2 * y 1 - 6 ∧
      (gradY g θ y) 1 = 2 * y 0 + 4 * y 1 - 6 := fun y ↦ by
    have h := hgradY θ y
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    have hb₀ := hb₂_rhs.1
    have hb₁ := hb₂_rhs.2
    rw [PiLp.sub_apply] at hb₀ hb₁
    simp only [PiLp.sub_apply, PiLp.add_apply, (hH_apply y).1, (hH_apply y).2] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hgradf_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      (gradient f x) 0 = 4 * x 0 + 2 * x 1 - 2 ∧
      (gradient f x) 1 = 2 * x 0 + 4 * x 1 - 4 := fun x ↦ by
    have h := hf_grad x
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp only [PiLp.sub_apply, (hH_apply x).1, (hH_apply x).2, hb₁_rhs.1, hb₁_rhs.2] at h0 h1
    exact ⟨h0, h1⟩
  have hmin_eq : lowerMin g θ = WithLp.toLp 2 ![1, 1] := by
    refine (hg.eq_lowerMin_of_gradY_eq_zero ?_).symm
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    · change (gradY g θ (WithLp.toLp 2 ![1, 1])) 0 = 0
      rw [(hgradY_theta _).1]; norm_num
    · change (gradY g θ (WithLp.toLp 2 ![1, 1])) 1 = 0
      rw [(hgradY_theta _).2]; norm_num
  have hhess01 : hessYY g θ (lowerMin g θ) 0 1 = 2 := by
    rw [hhess θ (lowerMin g θ)]; rfl
  have hjac_ne : jacYTheta g θ (lowerMin g θ) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hjac θ (lowerMin g θ)] at h00
    norm_num [B] at h00
  have hmin_ne : lowerMin g θ ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hmin_eq] at h00
    norm_num at h00
  have hHinv_grad : H⁻¹.toEuclideanLin (gradient f (lowerMin g θ)) = WithLp.toLp 2 ![1, 0] := by
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
      (hhess θ (lowerMin g θ) ▸ hg.isUnit_hessYY (lowerMin g θ))
    have hmul : H.toEuclideanLin (WithLp.toLp 2 ![1, 0]) = gradient f (lowerMin g θ) := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      · change (H.toEuclideanLin (WithLp.toLp 2 ![1, 0])) 0 = (gradient f (lowerMin g θ)) 0
        rw [(hH_apply _).1, (hgradf_eval _).1, hmin_eq]; norm_num
      · change (H.toEuclideanLin (WithLp.toLp 2 ![1, 0])) 1 = (gradient f (lowerMin g θ)) 1
        rw [(hH_apply _).2, (hgradf_eval _).2, hmin_eq]; norm_num
    rw [← hmul]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul H hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  have hexact_eq : exactHypergrad f g θ = WithLp.toLp 2 ![-2, -4] := by
    rw [exactHypergrad_eq_neg_jacYTheta_transpose_hessYY_inv, hjac, hhess, hHinv_grad]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    · change -(Bᵀ.toEuclideanLin (WithLp.toLp 2 ![1, 0])) 0 = -2
      rw [(hB_T_apply _).1]; norm_num
    · change -(Bᵀ.toEuclideanLin (WithLp.toLp 2 ![1, 0])) 1 = -4
      rw [(hB_T_apply _).2]; norm_num
  have hexact_ne : exactHypergrad f g θ ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hexact_eq] at h00
    norm_num at h00
  have hxtilde_eval : xtilde 0 = 3 / 2 ∧ xtilde 1 = 3 / 2 := by
    change (lowerGdIter g θ (1 / 4) 0 1) 0 = 3 / 2 ∧ (lowerGdIter g θ (1 / 4) 0 1) 1 = 3 / 2
    rw [lowerGdIter_succ, lowerGdIter_zero, lowerGdStep_def]
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      (hgradY_theta 0).1, (hgradY_theta 0).2]
    constructor <;> norm_num
  have hgradY_xtilde : (gradY g θ xtilde) 0 = 3 ∧ (gradY g θ xtilde) 1 = 3 := by
    rw [(hgradY_theta xtilde).1, (hgradY_theta xtilde).2, hxtilde_eval.1, hxtilde_eval.2]
    constructor <;> norm_num
  have heps_pos : 0 < ‖gradY g θ xtilde‖ / 2 := by
    refine div_pos (norm_pos_iff.mpr fun h0 ↦ ?_) zero_lt_two
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hgradY_xtilde.1] at h00; norm_num at h00
  have hqtilde_eval : qtilde 0 = 7 / 4 ∧ qtilde 1 = 5 / 4 := by
    change (quadGdIter f g θ xtilde (1 / 4) 1) 0 = 7 / 4 ∧
      (quadGdIter f g θ xtilde (1 / 4) 1) 1 = 5 / 4
    rw [quadGdIter_succ, quadGdIter_zero, quadGdStep_def,
      gradient_quadSubproblem_zero_of_isSymm f (hg.isSymm_hessYY xtilde)]
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      (hgradf_eval xtilde).1, (hgradf_eval xtilde).2, hxtilde_eval.1, hxtilde_eval.2]
    constructor <;> norm_num
  have hres_qtilde :
      ((hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde) 0 = 5 / 2 ∧
      ((hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde) 1 = 7 / 2 := by
    rw [hhess]
    simp only [PiLp.sub_apply, (hH_apply qtilde).1, (hH_apply qtilde).2,
      (hgradf_eval xtilde).1, (hgradf_eval xtilde).2, hqtilde_eval.1, hqtilde_eval.2,
      hxtilde_eval.1, hxtilde_eval.2]
    constructor <;> norm_num
  have hdelta_pos : 0 < ‖(hessYY g θ xtilde).toEuclideanLin qtilde - gradient f xtilde‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hres_qtilde.1] at h00; norm_num at h00
  have herr_pos : 0 < ‖iftEstimate g θ xtilde qtilde - exactHypergrad f g θ‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [iftEstimate_def, hjac, hexact_eq] at h00
    simp only [PiLp.sub_apply, PiLp.neg_apply, (hB_T_apply qtilde).1,
      hqtilde_eval.1, hqtilde_eval.2] at h00
    norm_num at h00
  have hB_pos : 0 < ‖jacYTheta g θ xtilde‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h00 := congrFun (congrFun h0 0) 0
    rw [hjac θ xtilde] at h00
    norm_num [B] at h00
  have herrCoeff_pos : 0 < errCoeff f g θ (0 / 2 ^ 2) 0 6 2 xtilde := by
    rw [errCoeff_def]
    linarith [hB_pos]
  have hgd_eq := iadGdEstimate_eq_iftEstimate_lowerGdIter f hg (1 / 4) 0 2
  have hxGd_eval : xGd 0 = 3 / 4 ∧ xGd 1 = 3 / 4 := by
    change (lowerGdIter g θ (1 / 4) 0 2) 0 = 3 / 4 ∧ (lowerGdIter g θ (1 / 4) 0 2) 1 = 3 / 4
    rw [lowerGdIter_succ, show lowerGdIter g θ (1 / 4) 0 1 = xtilde from rfl, lowerGdStep_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hxtilde_eval.1, hxtilde_eval.2,
      hgradY_xtilde.1, hgradY_xtilde.2]
    constructor <;> norm_num
  have hgd_ne : iadGdEstimate f g θ xGd (1 / 4) 2 ≠ 0 := by
    intro h0
    have hq0_eval : (iadGdState f g θ xGd (1 / 4) 0).2 0 = 5 / 2 ∧
        (iadGdState f g θ xGd (1 / 4) 0).2 1 = 1 / 2 := by
      rw [iadGdState_zero, (hgradf_eval xGd).1, (hgradf_eval xGd).2, hxGd_eval.1, hxGd_eval.2]
      constructor <;> norm_num
    have hq1_eval : (iadGdState f g θ xGd (1 / 4) 1).2 0 = -1 / 4 ∧
        (iadGdState f g θ xGd (1 / 4) 1).2 1 = -5 / 4 := by
      rw [iadGdState_succ, iadGdStep_snd, hhess]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, (hH_apply _).1, (hH_apply _).2,
        hq0_eval.1, hq0_eval.2]
      constructor <;> norm_num
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [iadGdEstimate_succ, iadGdEstimate_succ, iadGdEstimate_zero, zero_sub, hjac] at h00
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, (hB_T_apply _).1,
      hq0_eval.1, hq0_eval.2, hq1_eval.1, hq1_eval.2] at h00
    norm_num at h00
  have hhb_eq := iadHbEstimate_eq_iftEstimate_lowerHbIter f hg (1 / 4) (1 / 16) 0 0 2
  have hxHb_eval : xHb 0 = 27 / 32 ∧ xHb 1 = 27 / 32 := by
    have hs1 : (lowerHbState g θ (1 / 4) (1 / 16) 0 0 1).1 0 = 3 / 2 ∧
        (lowerHbState g θ (1 / 4) (1 / 16) 0 0 1).1 1 = 3 / 2 ∧
        (lowerHbState g θ (1 / 4) (1 / 16) 0 0 1).2 0 = 0 ∧
        (lowerHbState g θ (1 / 4) (1 / 16) 0 0 1).2 1 = 0 := by
      rw [lowerHbState_succ, lowerHbState_zero, lowerHbStep_def]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, (hgradY_theta 0).1, (hgradY_theta 0).2]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    change (lowerHbIter g θ (1 / 4) (1 / 16) 0 0 2) 0 = 27 / 32 ∧
      (lowerHbIter g θ (1 / 4) (1 / 16) 0 0 2) 1 = 27 / 32
    rw [lowerHbIter_succ, lowerHbIter_def]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      (hgradY_theta _).1, (hgradY_theta _).2, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2]
    constructor <;> norm_num
  have hhb_ne : iadHbEstimate f g θ xHb (1 / 4) (1 / 16) 2 ≠ 0 := by
    intro h0
    have hs0_eval : (iadHbState f g θ xHb (1 / 4) (1 / 16) 0).2.1 0 = 49 / 16 ∧
        (iadHbState f g θ xHb (1 / 4) (1 / 16) 0).2.1 1 = 17 / 16 := by
      rw [iadHbState_zero, (hgradf_eval xHb).1, (hgradf_eval xHb).2, hxHb_eval.1, hxHb_eval.2]
      constructor <;> norm_num
    have hs1_eval : (iadHbState f g θ xHb (1 / 4) (1 / 16) 1).2.1 0 = -87 / 256 ∧
        (iadHbState f g θ xHb (1 / 4) (1 / 16) 1).2.1 1 = -375 / 256 := by
      rw [iadHbState_succ, iadHbStep_snd_fst, iadHbState_zero, hhess]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, (hH_apply _).1, (hH_apply _).2,
        (hgradf_eval xHb).1, (hgradf_eval xHb).2, hxHb_eval.1, hxHb_eval.2]
      constructor <;> norm_num
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [iadHbEstimate_succ, iadHbEstimate_succ, iadHbEstimate_zero, zero_sub, hjac] at h00
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, (hB_T_apply _).1,
      hs0_eval.1, hs0_eval.2, hs1_eval.1, hs1_eval.2] at h00
    norm_num at h00
  exact ⟨hparam, hjac_lip, hf_upper, hhess01, hjac_ne, hmin_ne, hexact_ne, heps_pos,
    hdelta_pos, herr_pos,
    ⟨mul_pos herrCoeff_pos heps_pos, mul_pos (div_pos hB_pos zero_lt_two) hdelta_pos,
      aposteriori_hypergrad_bound hg hjac_lip hf_upper xtilde qtilde⟩,
    hgd_eq, hgd_ne, hhb_eq, hhb_ne, cgIterate_residual_le f hg xtilde 2,
    cgIterate_hessYY_residual_eq_zero hg xtilde 0 le_rfl⟩

end Sec51Witness

/-! ### Compiled-Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- **Counterexample to continuity-only regularity for parametric minimizers**: continuity of
`g y ·`, `gradY g · y`, and `hessYY g · y` in `θ`, together with uniform `LowerSmoothStrongConvex`
(`μ = L = 1`), does not imply differentiability of `lowerMin g` at `0`. On
`EuclideanSpace ℝ (Fin 1)`, `g(y, t) = (y 0) ^ 2 / 2 - |t 0| * (y 0)` satisfies all continuity
and strong-convexity assumptions, with `lowerMin g t = single 0 |t 0|`, which is not
differentiable at `0`. -/
theorem errata_ass_smoothness_continuity_only_counterexample :
    ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ t, LowerSmoothStrongConvex g t 1 1) ∧
        (∀ y, Continuous (fun t ↦ g y t)) ∧
        (∀ y, Continuous (fun t ↦ gradY g t y)) ∧
        (∀ y, Continuous (fun t ↦ hessYY g t y)) ∧
        ¬ DifferentiableAt ℝ (lowerMin g) 0 := by
  let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ |t 0|
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y t ↦ (y 0) ^ 2 / 2 - c t * (y 0)
  obtain ⟨hgradY, hhess, hlsc, hmin⟩ := shift_sq_half_calculus c
  have hc_cont : Continuous c := continuous_abs.comp (EuclideanSpace.proj (ι := Fin 1) 0).continuous
  refine ⟨g, hlsc, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun hdiff ↦ ?_⟩
  · exact continuous_const.sub (hc_cont.mul continuous_const)
  · rw [show (fun t ↦ gradY g t y) = fun t ↦ y - (c t) • EuclideanSpace.single 0 1 from
      funext fun t ↦ by
        rw [hgradY t y]
        ext i; fin_cases i; simp [EuclideanSpace.single]]
    exact continuous_const.sub (hc_cont.smul continuous_const)
  · rw [show (fun t ↦ hessYY g t y) = fun _ ↦ 1 from funext fun t ↦ hhess t y]
    exact continuous_const
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ray : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ s • e₀
    have hray0 : ray 0 = 0 := zero_smul ℝ e₀
    rw [← hray0] at hdiff
    have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ lowerMin g (ray s)) 0 :=
      hdiff.comp (0 : ℝ) ((differentiableAt_id (x := (0 : ℝ))).smul_const e₀)
    have hcomp : DifferentiableAt ℝ
        ((EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) ∘ (fun s : ℝ ↦ lowerMin g (ray s))) 0 :=
      ((EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).differentiableAt
        (x := lowerMin g (ray 0))).comp (0 : ℝ) h1
    have habs :
        (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) ∘ (fun s : ℝ ↦ lowerMin g (ray s)) =
          abs := by
      ext s
      change (lowerMin g (ray s)) 0 = |s|
      rw [hmin (ray s)]
      simp [ray, e₀, c, EuclideanSpace.single]
    rw [habs] at hcomp
    exact not_differentiableAt_abs_zero hcomp

/-- **Non-quadratic $3$-cycle counterexample for optimal Heavy Ball on lower-level problems**:
lifting the $C^2$ $1$-strongly convex $121$-smooth non-quadratic $3$-cycle function `g₀ : ℝ → ℝ`
from `Optimization.heavyBall_nonquadratic_threeCycle_counterexample` to
`g(y, t) = g₀ (y 0) - (t 0) * (y 0)` on `EuclideanSpace ℝ (Fin 1)` yields
`ParametricLowerSmoothStrongConvex g (fun _ ↦ 1) (fun _ ↦ 121)` and constant coupling
`jacYTheta g θ y = -1`, yet optimal Heavy Ball with `α = 4 / (√121 + √1)^2` and
`β = ((√121 - √1) / (√121 + √1))^2` remains bounded away from `lowerMin g θ` by at least `1` along
`14 + 3 * j` and fails to converge to `lowerMin g θ`. -/
theorem errata_hb_nonquadratic_threeCycle_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)),
      ParametricLowerSmoothStrongConvex g (fun _ ↦ 1) (fun _ ↦ 121) ∧
        (∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ 0 * ‖y₁ - y₂‖) ∧
        (∀ j : ℕ, 1 ≤ ‖lowerHbIter g θ (4 / (Real.sqrt 121 + Real.sqrt 1) ^ 2)
          (((Real.sqrt 121 - Real.sqrt 1) / (Real.sqrt 121 + Real.sqrt 1)) ^ 2)
          0 0 (14 + 3 * j) - lowerMin g θ‖) ∧
        ¬ Filter.Tendsto (fun k : ℕ ↦ lowerHbIter g θ (4 / (Real.sqrt 121 + Real.sqrt 1) ^ 2)
          (((Real.sqrt 121 - Real.sqrt 1) / (Real.sqrt 121 + Real.sqrt 1)) ^ 2) 0 0 k)
          Filter.atTop (nhds (lowerMin g θ)) := by
  obtain ⟨g₀, xStar, hC2, hsc, hlg, hmin_g₀, hα, hβ, hge1, hnot_lim⟩ :=
    Optimization.heavyBall_nonquadratic_threeCycle_counterexample
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y t ↦ g₀ (y 0) - (t 0) * (y 0)
  let θ : EuclideanSpace ℝ (Fin 1) := 0
  have he₀_0 : e₀ 0 = 1 := fin1_single_zero_one_apply
  have hC1_deriv : ContDiff ℝ 1 (deriv g₀) := ((contDiff_succ_iff_deriv (n := 1)).mp hC2).2.2
  have hderiv_diff : Differentiable ℝ (deriv g₀) := hC1_deriv.differentiable one_ne_zero
  have hgradY : ∀ t y, gradY g t y = (deriv g₀ (y 0) - t 0) • e₀ := fun t y ↦ by
    have hfd_g₀ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ g₀ (z 0))
        ((deriv g₀ (y 0)) • p0) y := by
      have hg₀_deriv : HasDerivAt g₀ (deriv g₀ (y 0)) (y 0) := by
        simpa using (hlg.hasFDerivAt (y 0)).hasDerivAt
      exact (hg₀_deriv.comp_hasFDerivAt y p0.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [p0, smul_eq_mul])
    have hfd := hfd_g₀.sub (p0.hasFDerivAt.const_mul (t 0))
    refine gradY_eq_of_hasFDerivAt_fin1 hfd fun v ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul, p0, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_one, PiLp.smul_apply]
    change deriv g₀ (y 0) * v 0 - t 0 * v 0 = v 0 * ((deriv g₀ (y 0) - t 0) * e₀ 0)
    rw [he₀_0]; ring
  have hhess : ∀ t y, hessYY g t y = Matrix.diagonal (fun _ ↦ deriv (deriv g₀) (y 0)) :=
    fun t y ↦ by
      refine hessYY_eq_of_hasFDerivAt_fin1 ?_
      rw [show gradY g t = fun z ↦ (deriv g₀ (z 0) - t 0) • e₀ from funext (hgradY t)]
      have hc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ deriv g₀ (z 0) - t 0)
          ((deriv (deriv g₀) (y 0)) • p0) y :=
        (((hderiv_diff (y 0)).hasDerivAt.comp_hasFDerivAt y p0.hasFDerivAt).sub_const
          (t 0)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [p0, smul_eq_mul])
      refine (hc.smul_const e₀).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      ext i; fin_cases i
      simp only [Fin.isValue, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        Fin.zero_eta, PiLp.smul_apply, Matrix.toEuclideanCLM_apply, Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, Matrix.diagonal_const_mulVec, Pi.smul_apply, p0]
      change deriv (deriv g₀) (y 0) * v 0 * e₀ 0 = deriv (deriv g₀) (y 0) * v 0
      rw [he₀_0]; ring
  have hd2_bounds : ∀ z : ℝ, 1 ≤ deriv (deriv g₀) z ∧ deriv (deriv g₀) z ≤ 121 := fun z ↦ by
    have hslope : Tendsto (slope (deriv g₀) z) (𝓝[>] z) (𝓝 (deriv (deriv g₀) z)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hderiv_diff z).hasDerivAt).mono_left
        (nhdsWithin_mono _ fun _ hy ↦ ne_of_gt (Set.mem_Ioi.mp hy))
    have hlo : ∀ᶠ y in 𝓝[>] z, 1 ≤ slope (deriv g₀) z y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hpos : 0 < y - z := sub_pos.mpr (Set.mem_Ioi.mp hy)
      have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hsc
        hlg.hasFDerivAt y z
      simp only [one_mul, Real.norm_eq_abs, sq_abs, Real.inner_apply] at hmono
      rw [slope_def_field]
      exact (one_le_div hpos).mpr (by nlinarith)
    have hhi : ∀ᶠ y in 𝓝[>] z, slope (deriv g₀) z y ≤ 121 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hpos : 0 < y - z := sub_pos.mpr (Set.mem_Ioi.mp hy)
      have hlip := hlg.lipschitz y z
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at hlip
      rw [slope_def_field]
      exact (div_le_iff₀ hpos).mpr (le_trans (le_abs_self _) hlip)
    exact ⟨ge_of_tendsto hslope hlo, le_of_tendsto hslope hhi⟩
  have hparam : ParametricLowerSmoothStrongConvex g (fun _ ↦ 1) (fun _ ↦ 121) := by
    refine ⟨?_, fun t ↦ ⟨by norm_num, by norm_num, ?_, fun y ↦ ?_⟩⟩
    · have hfun : Function.uncurry
          (fun (t : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) ↦ gradY g t y) =
          fun p ↦ (deriv g₀ (p.2 0) - p.1 0) • e₀ := by
        ext ⟨t, y⟩ i
        simp [Function.uncurry, hgradY t y]
      rw [hfun]
      have hfst : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          p.1 0) := p0.contDiff.comp contDiff_fst
      have hsnd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          deriv g₀ (p.2 0)) := hC1_deriv.comp (p0.contDiff.comp contDiff_snd)
      exact (hsnd.sub hfst).smul contDiff_const
    · have hg₀_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ g₀ (y 0)) :=
        hC2.comp (p0.contDiff.of_le le_top)
      exact hg₀_cd.sub (contDiff_const.mul (p0.contDiff.of_le le_top))
    · rw [hhess t y]
      exact loewner_fin1_scalar_bounds (hd2_bounds (y 0)).1 (hd2_bounds (y 0)).2
  have hjac : ∀ y : EuclideanSpace ℝ (Fin 1), jacYTheta g θ y = -1 := fun y ↦ by
    have hfd : HasFDerivAt (fun t ↦ gradY g t y) (-ContinuousLinearMap.id ℝ _) θ := by
      have hfun : (fun t ↦ gradY g t y) = fun t ↦ (deriv g₀ (y 0)) • e₀ - t := by
        ext t i; fin_cases i; simp [hgradY t y, e₀, EuclideanSpace.single]
      rw [hfun]
      exact ((hasFDerivAt_const _ θ).sub (hasFDerivAt_id (𝕜 := ℝ) θ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    ext j k; fin_cases j; fin_cases k
    rw [jacYTheta_apply, hfd.fderiv]
    simp [EuclideanSpace.single]
  have hjac_lip : ∀ y₁ y₂, ‖jacYTheta g θ y₁ - jacYTheta g θ y₂‖ ≤ 0 * ‖y₁ - y₂‖ :=
    fun y₁ y₂ ↦ by rw [hjac y₁, hjac y₂, sub_self, norm_zero, zero_mul]
  have hmin_eq : lowerMin g θ = xStar • e₀ := by
    have hmin_pt : IsMinOn (fun y ↦ g y θ) Set.univ (xStar • e₀) := fun y _ ↦ by
      have hm := (hmin_g₀ xStar).mpr rfl (Set.mem_univ (y 0))
      have hx0 : (xStar • e₀) 0 = xStar := by simp [e₀, EuclideanSpace.single]
      simpa [g, θ, hx0] using hm
    exact (eq_lowerMin_of_isMinOn_of_existsUnique
      ((hparam.lower θ).existsUnique_isMinOn) hmin_pt).symm
  have hiter_eq : ∀ k : ℕ,
      lowerHbIter g θ (1 / 36) (25 / 36) 0 0 k =
        (Optimization.heavyBallIter (deriv g₀) (1 / 36) (25 / 36) 0 0 k) • e₀ := by
    have hst : ∀ m : ℕ,
        lowerHbState g θ (1 / 36) (25 / 36) 0 0 m =
          ((Optimization.heavyBallPair (deriv g₀) (1 / 36) (25 / 36) 0 0 m).1 • e₀,
            (Optimization.heavyBallPair (deriv g₀) (1 / 36) (25 / 36) 0 0 m).2 • e₀) :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [lowerHbState_succ, ih, lowerHbStep_def, Optimization.heavyBallPair_succ,
            Optimization.heavyBallStep_def, hgradY]
          have hcoord0 : ∀ a : ℝ, (a • e₀) 0 = a := fun a ↦ by simp [e₀, EuclideanSpace.single]
          simp only [θ, PiLp.zero_apply, sub_zero, hcoord0, smul_eq_mul]
          refine Prod.ext ?_ rfl
          module
    intro k
    rw [lowerHbIter_def, hst k, Optimization.heavyBallIter_def]
  have hge1' : ∀ j : ℕ, 1 ≤ ‖lowerHbIter g θ (4 / (Real.sqrt 121 + Real.sqrt 1) ^ 2)
      (((Real.sqrt 121 - Real.sqrt 1) / (Real.sqrt 121 + Real.sqrt 1)) ^ 2)
      0 0 (14 + 3 * j) - lowerMin g θ‖ := fun j ↦ by
    rw [hα, hβ, hiter_eq, hmin_eq, ← sub_smul, norm_smul,
      show ‖e₀‖ = 1 by simp [e₀, EuclideanSpace.single, PiLp.norm_single], mul_one,
      Real.norm_eq_abs]
    exact hge1 j
  have hnot_lim' : ¬ Filter.Tendsto (fun k : ℕ ↦ lowerHbIter g θ
      (4 / (Real.sqrt 121 + Real.sqrt 1) ^ 2)
      (((Real.sqrt 121 - Real.sqrt 1) / (Real.sqrt 121 + Real.sqrt 1)) ^ 2) 0 0 k)
      Filter.atTop (nhds (lowerMin g θ)) := fun hlim ↦ by
    rw [hα, hβ] at hlim
    have hproj : Filter.Tendsto (fun k : ℕ ↦
        (lowerHbIter g θ (1 / 36) (25 / 36) 0 0 k) 0) Filter.atTop (nhds ((lowerMin g θ) 0)) :=
      (p0.continuous.tendsto (lowerMin g θ)).comp hlim
    have hfun : (fun k : ℕ ↦ (lowerHbIter g θ (1 / 36) (25 / 36) 0 0 k) 0) =
        fun k : ℕ ↦ Optimization.heavyBallIter (deriv g₀) (1 / 36) (25 / 36) 0 0 k := by
      ext k; rw [hiter_eq k]; simp [e₀, EuclideanSpace.single]
    rw [hfun, hmin_eq] at hproj
    change Tendsto _ atTop (𝓝 (xStar * e₀ 0)) at hproj
    rw [he₀_0, mul_one] at hproj
    exact hnot_lim hproj
  exact ⟨g, θ, hparam, hjac_lip, hge1', hnot_lim'⟩

/-- **Boundary step-size counterexample for IAD+HB**:
for `f(y) = y 0`, `g(y, t) = (y 0)^2 / 2 - (t 0) * (y 0)`, and `θ = e₀` on
`EuclideanSpace ℝ (Fin 1)` (`μ = L = 1`, `Bmax = 1`), at the boundary step size
`α = 2 = 2 * (1 + β) / L` with `β = 0 ∈ [0, 1)`, the IAD+HB error equals `1` for every `K : ℕ`,
refuting any contraction rate `lamHB < 1`. -/
theorem errata_iadHb_boundary_stepsize_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : EuclideanSpace ℝ (Fin 1)),
      ParametricLowerSmoothStrongConvex g (fun _ ↦ 1) (fun _ ↦ 1) ∧
        LowerJacobianLipschitz g θ 0 0 ∧ UpperGradLipschitz f 0 ∧
        (∀ y, ‖jacYTheta g θ y‖ ≤ 1) ∧
        (0 : ℝ) ∈ Set.Ico 0 1 ∧ (2 : ℝ) = 2 * (1 + 0) / 1 ∧
        ¬ ∃ lamHB ∈ Set.Ico (0 : ℝ) 1, ∀ γ > 0, ∃ c > 0, ∀ K : ℕ,
          let xK := lowerHbIter g θ 2 0 0 0 K
          ‖iadHbEstimate f g θ xK 2 0 K - (iftMatrix g θ xK).toEuclideanLin (gradient f xK)‖ ≤
            c * (lamHB + γ) ^ K * (1 / 1) * ‖gradient f xK‖ := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y t ↦ (y 0) ^ 2 / 2 - (t 0) * (y 0)
  let θ : EuclideanSpace ℝ (Fin 1) := e₀
  obtain ⟨hgradY, hhess, hlsc, _⟩ := shift_sq_half_calculus (fun t ↦ t 0)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hf_grad : ∀ y, gradient f y = e₀ := fun y ↦ by
    have hfd : HasFDerivAt f (innerSL ℝ e₀) y := by
      refine p0.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [p0, e₀, innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.single]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      simpa only [show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e₀ =
        innerSL ℝ e₀ by ext; simp] using hfd)).gradient
  have hparam : ParametricLowerSmoothStrongConvex g (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨?_, hlsc⟩
    have hfun : Function.uncurry
        (fun (t : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) ↦ gradY g t y) =
        fun p ↦ p.2 - p.1 := by
      ext ⟨t, y⟩ i; fin_cases i
      change (gradY g t y) 0 = y 0 - t 0
      rw [hgradY t y]; simp [EuclideanSpace.single]
    rw [hfun]
    exact contDiff_snd.sub contDiff_fst
  have hjac : ∀ y, jacYTheta g θ y = -1 := fun y ↦ by
    have hfd : HasFDerivAt (fun t ↦ gradY g t y) (-ContinuousLinearMap.id ℝ _) θ := by
      have hfun : (fun t ↦ gradY g t y) = fun t ↦ y - t := by
        ext t i; fin_cases i
        change (gradY g t y) 0 = y 0 - t 0
        rw [hgradY t y]; simp [EuclideanSpace.single]
      rw [hfun]
      exact ((hasFDerivAt_const y θ).sub (hasFDerivAt_id (𝕜 := ℝ) θ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    ext j k; fin_cases j; fin_cases k
    rw [jacYTheta_apply, hfd.fderiv]
    simp [EuclideanSpace.single]
  have hjac_lip : LowerJacobianLipschitz g θ 0 0 :=
    ⟨le_rfl, le_rfl,
      fun y₁ y₂ ↦ by rw [hhess θ y₁, hhess θ y₂, sub_self, norm_zero, zero_mul],
      fun y₁ y₂ ↦ by rw [hjac y₁, hjac y₂, sub_self, norm_zero, zero_mul]⟩
  have hf_upper : UpperGradLipschitz f 0 :=
    ⟨le_rfl, fun _ ↦ p0.differentiableAt, fun x₁ x₂ ↦ by simp [hf_grad]⟩
  have hB : ∀ y, ‖jacYTheta g θ y‖ ≤ 1 := fun y ↦ by
    rw [hjac y, norm_neg]
    exact Matrix.l2_opNorm_one_le
  have hquad_iter : ∀ (y : EuclideanSpace ℝ (Fin 1)) (K : ℕ),
      quadGdIter f g θ y 2 K - e₀ = ((-1 : ℝ) ^ (K + 1)) • e₀ := fun y K ↦ by
    induction K with
    | zero => simp [pow_one]
    | succ K ih =>
      rw [quadGdIter_succ, quadGdStep_def,
        gradient_quadSubproblem_of_isSymm f ((hlsc θ).isSymm_hessYY y),
        hhess, hf_grad, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        show quadGdIter f g θ y 2 K - (2 : ℝ) • (quadGdIter f g θ y 2 K - e₀) - e₀ =
          -(quadGdIter f g θ y 2 K - e₀) by module, ih, ← neg_smul]
      congr 1; ring
  refine ⟨f, g, θ, hparam, hjac_lip, hf_upper, hB, ⟨le_rfl, zero_lt_one⟩, by norm_num, ?_⟩
  rintro ⟨lamHB, hlam, hrate⟩
  let γ : ℝ := (1 - lamHB) / 2
  have hγ : 0 < γ := div_pos (sub_pos.mpr hlam.2) zero_lt_two
  obtain ⟨c, _, hbound⟩ := hrate γ hγ
  have hq0 : 0 ≤ lamHB + γ := by dsimp only [γ]; linarith [hlam.1]
  have hq1 : lamHB + γ < 1 := by dsimp only [γ]; linarith [hlam.2]
  have hlim : Filter.Tendsto (fun K : ℕ ↦ c * (lamHB + γ) ^ K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul c
  obtain ⟨K, hK⟩ := (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hb := hbound K
  dsimp only at hb
  have herr_one : ‖iadHbEstimate f g θ (lowerHbIter g θ 2 0 0 0 K) 2 0 K -
      (iftMatrix g θ (lowerHbIter g θ 2 0 0 0 K)).toEuclideanLin
        (gradient f (lowerHbIter g θ 2 0 0 0 K))‖ = 1 := by
    let xK := lowerHbIter g θ 2 0 0 0 K
    rw [iadHbEstimate_zero_momentum,
      iadGdEstimate_eq_iftEstimate_of_isSymm f ((hlsc θ).isSymm_hessYY xK),
      iftEstimate_def, hjac xK, iftMatrix_def, hjac xK, hhess θ xK, hf_grad xK,
      inv_one, Matrix.transpose_neg, Matrix.transpose_one, neg_neg, Matrix.mul_one,
      map_neg, LinearMap.neg_apply, neg_neg, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    simp only [LinearMap.id_apply]
    rw [hquad_iter xK K, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_pow,
      abs_neg, abs_one, one_pow]
  rw [herr_one, hf_grad, he₀_norm, div_one, mul_one, mul_one] at hb
  linarith

end ErrataCounterexamples

end Papers.arxiv_2301_04764

end
