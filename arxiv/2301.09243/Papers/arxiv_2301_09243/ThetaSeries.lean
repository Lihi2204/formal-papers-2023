module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuhira Nagano, "On Riemann type relations
   for theta functions on bounded symmetric domains of type I", arXiv:2301.09243,
   https://arxiv.org/abs/2301.09243, DOI: https://doi.org/10.1016/j.laa.2023.05.003. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.HermitianHalfSpace
public import Papers.arxiv_2301_09243.ImaginaryQuadratic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Theta Series on Type $\mathrm{I}$ Hermitian Upper Half-Spaces

This module develops holomorphic Hermitian theta series with characteristics associated to an
imaginary quadratic field $K = \mathbb{Q}(\sqrt{-d})$ ($d > 0$) on the Type $\mathrm{I}$ Hermitian
upper half-space $\mathbb{H}_{\mathrm{I}}^{(g)}$, proving absolute and locally uniform convergence
via explicit Gaussian lattice majorants, characteristic reduction identities, Matsumoto's
convention bridge, column and block-diagonal product factorizations, and real-positivity plus
strict radial monotonicity along imaginary scalar basepoints $W = t i I_g$ ($t > 0$).

## Main declarations

* `hermitianThetaCharTerm`, `hermitianThetaChar`,
  `hermitianThetaP`: rectangular-characteristic theta summand, theta series
  $\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W)$, and zero-characteristic specialization
  $\Theta^P(W)$.
* `hermitianThetaVecTerm`, `hermitianThetaVec`,
  `hermitianTheta`: column-vector theta summand, theta series
  $\Theta\begin{bmatrix} a \\ b \end{bmatrix}(W)$, and zero-characteristic specialization
  $\Theta(W)$.
* `matsumotoThetaTerm`, `matsumotoTheta`: Matsumoto's theta series
  $\widecheck{\Theta}\begin{bmatrix} a \\ b \end{bmatrix}(W)$ with parity-dependent quadratic and
  linear scaling depending on $-d \bmod 4$.
* `thetaGaussianMajorant`, `summable_thetaGaussianMajorant`,
  `exists_pos_forall_mem_isCompact_le_re_trace`,
  `exists_summable_majorant_hermitianThetaCharTerm_of_isCompact`,
  `summable_norm_hermitianThetaCharTerm`,
  `summable_hermitianThetaCharTerm`,
  `tendstoUniformlyOn_hermitianThetaCharTerm_of_isCompact`,
  `continuousOn_hermitianThetaChar_of_isCompact`: uniform positive coercivity on
  compact subsets of $\mathbb{H}_{\mathrm{I}}^{(g)}$, explicit summable Gaussian majorants,
  absolute summability, uniform convergence, and continuity on compact sets.
* `hermitianThetaChar_zero_cols`, `hermitianThetaChar_add_intMat`,
  `hermitianThetaChar_intMat_add`, `hermitianThetaChar_congr_intMat`,
  `hermitianThetaVec_add_int`, `hermitianThetaVec_congr_int`,
  `hermitianThetaVec_unit_smul`: degenerate $h = 0$ evaluation, integral
  characteristic periodicity, and $\mathfrak{O}_K^\times$ unit invariance.
* `hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one`,
  `hermitianThetaVec_two_smul_eq_exp_mul_matsumotoTheta_of_mod_four_eq_one`:
  exact exponential-factor conversions between `hermitianThetaVec` and `matsumotoTheta`.
* `hermitianThetaChar_fin_one`, `hermitianThetaChar_one`,
  `hermitianThetaChar_diagonal`, `hermitianThetaChar_diagonal_rat`,
  `hermitianThetaChar_reindex_fromBlocks`: $h = 1$ reduction, identity and diagonal
  product factorizations, and positive-definite block-diagonal factorization.
* `im_hermitianThetaVec_zero_ofReal_smul_I_smul_one`,
  `re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_pos`,
  `hermitianThetaVec_zero_ofReal_smul_I_smul_one_ne_zero`,
  `re_hermitianThetaVec_zero_zero_ofReal_smul_I_smul_one_strictAnti`:
  real-positivity, nonvanishing, and strict monotone decrease in $t > 0$ along $W = t i I_g$.

## Source correspondence

* Zero-characteristic vector theta `\label{ThetaCon}` (lines 186–192):
  `hermitianTheta`, `hermitianTheta_def`,
  `hermitianTheta_eq_tsum`.
* Matrix-characteristic theta `\label{ThetaAB}` and $\Theta^P$ (lines 316–335):
  `hermitianThetaCharTerm`, `norm_hermitianThetaCharTerm`,
  `hermitianThetaChar`, `hermitianThetaP`,
  `hermitianThetaP_eq_tsum`.
* Absolute and compact-uniform convergence of `\label{ThetaAB}` (lines 324–325, 339–355):
  `exists_pos_forall_mem_isCompact_le_re_trace`,
  `thetaGaussianMajorant`, `summable_thetaGaussianMajorant`,
  `exists_summable_majorant_hermitianThetaCharTerm_of_isCompact`,
  `summable_norm_hermitianThetaCharTerm`,
  `summable_hermitianThetaCharTerm`,
  `tendstoUniformlyOn_hermitianThetaCharTerm_of_isCompact`.
* Column-vector theta `\label{theta1}` and symmetries `\label{ThetaRed}` (lines 524–538):
  `hermitianThetaVecTerm`, `hermitianThetaVec`,
  `hermitianThetaChar_add_intMat`, `hermitianThetaVec_add_int`,
  `hermitianThetaVec_unit_smul`.
* Matsumoto's theta `\label{thetaM}` and `\label{RemMatTheta}` (lines 540–557):
  `matsumotoThetaTerm`, `matsumotoTheta`,
  `hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one`,
  `hermitianThetaVec_two_smul_eq_exp_mul_matsumotoTheta_of_mod_four_eq_one`.
* Product factorizations `\label{ProdTheta1}`, and block step of
  `\label{ThmQ}` (lines 569–595, 695–710): `hermitianThetaChar_fin_one`,
  `hermitianThetaChar_one`, `hermitianThetaChar_diagonal`,
  `hermitianThetaChar_diagonal_rat`,
  `hermitianThetaChar_reindex_fromBlocks`.

## Formalization Notes

None.
-/

public section

open Complex Filter Matrix NumberField Polynomial Topology
open scoped ComplexOrder Matrix QuadraticAlgebra

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 1. Theta Series Definitions and Termwise APIs -/

section Definitions

/-- Summand of the matrix-characteristic Hermitian theta series associated to `ImagQuadField d`:
$$\exp\Bigl(\pi i\,\mathrm{Tr}\bigl((N_{\mathbb{C}} + A_{0,\mathbb{C}})^H W
(N_{\mathbb{C}} + A_{0,\mathbb{C}}) P\bigr) +
2\pi i\,\mathrm{Re}\,\mathrm{Tr}\bigl((N_{\mathbb{C}} + A_{0,\mathbb{C}})^H
B_{0,\mathbb{C}}\bigr)\Bigr).$$ -/
noncomputable def hermitianThetaCharTerm (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) : ℂ :=
  let X : Matrix (Fin g) (Fin h) ℂ :=
    mapImagQuadComplex d (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)
  let Bℂ : Matrix (Fin g) (Fin h) ℂ := mapImagQuadComplex d B₀
  Complex.exp (↑Real.pi * Complex.I * Matrix.trace (Xᴴ * W * X * P) +
    2 * ↑Real.pi * Complex.I * ↑(Matrix.trace (Xᴴ * Bℂ)).re)

/-- Definitional unfolding of `hermitianThetaCharTerm`. -/
theorem hermitianThetaCharTerm_def (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    hermitianThetaCharTerm d P A₀ B₀ W N =
      let X : Matrix (Fin g) (Fin h) ℂ :=
        mapImagQuadComplex d (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)
      let Bℂ : Matrix (Fin g) (Fin h) ℂ := mapImagQuadComplex d B₀
      Complex.exp (↑Real.pi * Complex.I * Matrix.trace (Xᴴ * W * X * P) +
        2 * ↑Real.pi * Complex.I * ↑(Matrix.trace (Xᴴ * Bℂ)).re) := by
  unfold hermitianThetaCharTerm; rfl

/-- Explicit exponential rewrite for `hermitianThetaCharTerm` with algebraic rational real trace
in the linear characteristic phase. -/
theorem hermitianThetaCharTerm_apply (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    hermitianThetaCharTerm d P A₀ B₀ W N =
      Complex.exp (↑Real.pi * Complex.I *
          Matrix.trace ((mapImagQuadComplex d
              (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀))ᴴ * W *
            mapImagQuadComplex d
              (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀) * P) +
        2 * ↑Real.pi * Complex.I *
          ((((Matrix.trace
            ((N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)ᴴ *
              B₀)).re : ℚ) : ℂ))) := by
  rw [hermitianThetaCharTerm_def]
  dsimp only
  rw [mapImagQuadComplex_def, mapImagQuadComplex_def,
    re_trace_conjTranspose_mul_map_imagQuadToComplex, Complex.ofReal_ratCast]

@[simp, grind =] theorem hermitianThetaCharTerm_zero_cols (d : ℕ) [NeZero d] {g : ℕ}
    (P : Matrix (Fin 0) (Fin 0) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin 0) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) (N : Matrix (Fin g) (Fin 0) (𝓞 (ImagQuadField d))) :
    hermitianThetaCharTerm d P A₀ B₀ W N = 1 := by
  rw [hermitianThetaCharTerm_def]
  simp [Matrix.trace]

/-- Specialization of `hermitianThetaCharTerm` to zero characteristics $A_0 = 0$ and $B_0 = 0$. -/
theorem hermitianThetaCharTerm_zero_zero (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (W : Matrix (Fin g) (Fin g) ℂ)
    (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    hermitianThetaCharTerm d P 0 0 W N =
      Complex.exp (↑Real.pi * Complex.I *
        Matrix.trace ((mapImagQuadComplex d
            (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))))ᴴ * W *
          mapImagQuadComplex d
            (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))) * P)) := by
  rw [hermitianThetaCharTerm_def]
  have hB0 : mapImagQuadComplex d (0 : Matrix (Fin g) (Fin h) (ImagQuadField d)) = 0 :=
    Matrix.ext fun _ _ ↦ by simp
  simp [hB0]

@[simp, grind =] theorem hermitianThetaCharTerm_add_map_algebraMap (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) (N N₀ : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    hermitianThetaCharTerm d P
        (A₀ + N₀.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))) B₀ W N =
      hermitianThetaCharTerm d P A₀ B₀ W (N + N₀) := by
  rw [hermitianThetaCharTerm_def, hermitianThetaCharTerm_def]
  have hadd : N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
      (A₀ + N₀.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))) =
      (N + N₀).map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀ :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.map_apply, map_add]
      abel
  simp only [hadd]

/-- Norm of `hermitianThetaCharTerm` for Hermitian $P$: the linear characteristic phase has unit
modulus and the quadratic trace imaginary part equals
$\mathrm{Re}\,\mathrm{Tr}(X^H (\mathrm{Im}_H W) X P)$. -/
theorem norm_hermitianThetaCharTerm (d : ℕ) [NeZero d] {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.IsHermitian)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (W : Matrix (Fin g) (Fin g) ℂ)
    (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    let X : Matrix (Fin g) (Fin h) ℂ :=
      mapImagQuadComplex d (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)
    ‖hermitianThetaCharTerm d P A₀ B₀ W N‖ =
      Real.exp (-Real.pi * (Matrix.trace (Xᴴ * W.hermitianIm * X * P)).re) := by
  dsimp only
  set X : Matrix (Fin g) (Fin h) ℂ :=
    mapImagQuadComplex d (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)
  set Bℂ : Matrix (Fin g) (Fin h) ℂ := mapImagQuadComplex d B₀
  rw [hermitianThetaCharTerm_def, Complex.norm_exp]
  congr 1
  have hre1 : (↑Real.pi * Complex.I * Matrix.trace (Xᴴ * W * X * P)).re =
      -Real.pi * (Matrix.trace (Xᴴ * W * X * P)).im := by
    simp [mul_assoc]
  have hre2 : (2 * ↑Real.pi * Complex.I * ↑(Matrix.trace (Xᴴ * Bℂ)).re).re = 0 := by
    simp [mul_assoc]
  rw [Complex.add_re, hre1, hre2, add_zero, Matrix.im_trace_conjTranspose_mul_mul_mul W X hP]

/-- Matrix-characteristic Hermitian theta series
$\Theta^P\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W) = \sum_{N \in \mathrm{Mat}(g,h;\mathfrak{O}_K)}
\text{hermitianThetaCharTerm}(d, P, A_0, B_0, W, N)$. -/
noncomputable def hermitianThetaChar (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑' N, hermitianThetaCharTerm d P A₀ B₀ W N

/-- Definitional unfolding of `hermitianThetaChar`. -/
theorem hermitianThetaChar_def (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d P A₀ B₀ W = ∑' N, hermitianThetaCharTerm d P A₀ B₀ W N := by
  unfold hermitianThetaChar; rfl

/-- Zero-characteristic matrix-weighted Hermitian theta series $\Theta^P(W) =
\Theta^P\begin{bmatrix} 0 \\ 0 \end{bmatrix}(W)$. -/
noncomputable def hermitianThetaP (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  hermitianThetaChar d P 0 0 W

/-- Definitional unfolding of `hermitianThetaP`. -/
theorem hermitianThetaP_def (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaP d P W = hermitianThetaChar d P 0 0 W := by
  unfold hermitianThetaP; rfl

/-- Explicit `tsum` expansion of $\Theta^P(W)$ over $N \in \mathrm{Mat}(g, h; \mathfrak{O}_K)$. -/
theorem hermitianThetaP_eq_tsum (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaP d P W =
      ∑' N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)),
        Complex.exp (↑Real.pi * Complex.I *
          Matrix.trace ((mapImagQuadComplex d
              (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))))ᴴ * W *
            mapImagQuadComplex d
              (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))) * P)) := by
  rw [hermitianThetaP_def, hermitianThetaChar_def]
  exact tsum_congr (hermitianThetaCharTerm_zero_zero d P W)

/-- Summand of the column-vector Hermitian theta series with characteristics $a, b \in K^g$:
$$\exp\Bigl(\pi i\,(n_{\mathbb{C}} + a_{\mathbb{C}})^H W (n_{\mathbb{C}} + a_{\mathbb{C}}) +
2\pi i\,\mathrm{Re}\bigl((n_{\mathbb{C}} + a_{\mathbb{C}})^H b_{\mathbb{C}}\bigr)\Bigr).$$ -/
noncomputable def hermitianThetaVecTerm (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → 𝓞 (ImagQuadField d)) : ℂ :=
  let x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
  let bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
  Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (W *ᵥ x)) +
    2 * ↑Real.pi * Complex.I * ↑(star x ⬝ᵥ bℂ).re)

/-- Definitional unfolding of `hermitianThetaVecTerm`. -/
theorem hermitianThetaVecTerm_def (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → 𝓞 (ImagQuadField d)) :
    hermitianThetaVecTerm d a b W n =
      let x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
      let bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
      Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (W *ᵥ x)) +
        2 * ↑Real.pi * Complex.I * ↑(star x ⬝ᵥ bℂ).re) := by
  unfold hermitianThetaVecTerm; rfl

@[simp] theorem hermitianThetaVecTerm_add_coe (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ)
    (n ν : Fin g → 𝓞 (ImagQuadField d)) :
    hermitianThetaVecTerm d (a + fun i ↦ (ν i : ImagQuadField d)) b W n =
      hermitianThetaVecTerm d a b W (n + ν) := by
  rw [hermitianThetaVecTerm_def, hermitianThetaVecTerm_def]
  have hx : (fun i ↦ imagQuadToComplex d
      ((n i : ImagQuadField d) + (a + fun j ↦ (ν j : ImagQuadField d)) i)) =
      fun i ↦ imagQuadToComplex d (((n + ν) i : ImagQuadField d) + a i) := by
    funext i
    refine congrArg (imagQuadToComplex d) ?_
    simp only [Pi.add_apply, RingOfIntegers.coe_eq_algebraMap, map_add]
    abel
  simp only [hx]

/-- Norm of `hermitianThetaVecTerm`: $\exp(-\pi\,\mathrm{Re}(x^H (\mathrm{Im}_H W) x))$. -/
theorem norm_hermitianThetaVecTerm (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → 𝓞 (ImagQuadField d)) :
    let x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
    ‖hermitianThetaVecTerm d a b W n‖ =
      Real.exp (-Real.pi * (star x ⬝ᵥ (W.hermitianIm *ᵥ x)).re) := by
  dsimp only
  set x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
  set bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
  rw [hermitianThetaVecTerm_def, Complex.norm_exp]
  congr 1
  have hre1 : (↑Real.pi * Complex.I * (star x ⬝ᵥ (W *ᵥ x))).re =
      -Real.pi * (star x ⬝ᵥ (W *ᵥ x)).im := by simp [mul_assoc]
  have hre2 : (2 * ↑Real.pi * Complex.I * ↑(star x ⬝ᵥ bℂ).re).re = 0 := by simp [mul_assoc]
  rw [Complex.add_re, hre1, hre2, add_zero, Matrix.im_star_dotProduct_mulVec]

/-- Column-vector Hermitian theta series $\Theta\begin{bmatrix} a \\ b \end{bmatrix}(W)$ over
$n \in \mathfrak{O}_K^g$. -/
noncomputable def hermitianThetaVec (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑' n, hermitianThetaVecTerm d a b W n

/-- Definitional unfolding of `hermitianThetaVec`. -/
theorem hermitianThetaVec_def (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec d a b W = ∑' n, hermitianThetaVecTerm d a b W n := by
  unfold hermitianThetaVec; rfl

/-- Zero-characteristic Hermitian theta series $\Theta(W) =
\Theta\begin{bmatrix} 0 \\ 0 \end{bmatrix}(W)$ over $n \in \mathfrak{O}_K^g$. -/
noncomputable def hermitianTheta (d : ℕ) [NeZero d] {g : ℕ}
    (W : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  hermitianThetaVec d 0 0 W

/-- Definitional unfolding of `hermitianTheta`. -/
theorem hermitianTheta_def (d : ℕ) [NeZero d] {g : ℕ} (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianTheta d W = hermitianThetaVec d 0 0 W := by
  unfold hermitianTheta; rfl

/-- Explicit `tsum` expansion of $\Theta(W)$ over $n \in \mathfrak{O}_K^g$. -/
theorem hermitianTheta_eq_tsum (d : ℕ) [NeZero d] {g : ℕ} (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianTheta d W =
      ∑' n : Fin g → 𝓞 (ImagQuadField d),
        Complex.exp (↑Real.pi * Complex.I *
          (star (fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)) ⬝ᵥ
            (W *ᵥ fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)))) := by
  rw [hermitianTheta_def, hermitianThetaVec_def]
  refine tsum_congr fun n ↦ ?_
  rw [hermitianThetaVecTerm_def]
  simp

/-- Summand of Matsumoto's Hermitian theta series $\widecheck{\Theta}\begin{bmatrix} a \\ b
\end{bmatrix}(W)$, splitting on whether $-d \equiv 1 \pmod{4}$ (using $2 W$ and $4\pi i$) or
$-d \not\equiv 1 \pmod{4}$ (using $W$ and $2\pi i$). -/
noncomputable def matsumotoThetaTerm (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → 𝓞 (ImagQuadField d)) : ℂ :=
  let x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
  let nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
  let bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
  if (-(d : ℤ)) % 4 = 1 then
    Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (((2 : ℂ) • W) *ᵥ x)) +
      4 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re)
  else
    Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (W *ᵥ x)) +
      2 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re)

/-- Definitional unfolding of `matsumotoThetaTerm`. -/
theorem matsumotoThetaTerm_def (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → 𝓞 (ImagQuadField d)) :
    matsumotoThetaTerm d a b W n =
      let x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
      let nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
      let bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
      if (-(d : ℤ)) % 4 = 1 then
        Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (((2 : ℂ) • W) *ᵥ x)) +
          4 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re)
      else
        Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (W *ᵥ x)) +
          2 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re) := by
  unfold matsumotoThetaTerm; rfl

/-- Evaluation of `matsumotoThetaTerm` when $-d \equiv 1 \pmod{4}$. -/
theorem matsumotoThetaTerm_of_mod_four_eq_one {d : ℕ} [NeZero d] {g : ℕ}
    (hd4 : (-(d : ℤ)) % 4 = 1) (a b : Fin g → ImagQuadField d)
    (W : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → 𝓞 (ImagQuadField d)) :
    matsumotoThetaTerm d a b W n =
      let x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
      let nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
      let bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
      Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (((2 : ℂ) • W) *ᵥ x)) +
        4 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re) := by
  simp [matsumotoThetaTerm_def, hd4]

/-- Evaluation of `matsumotoThetaTerm` when $-d \not\equiv 1 \pmod{4}$. -/
theorem matsumotoThetaTerm_of_mod_four_ne_one {d : ℕ} [NeZero d] {g : ℕ}
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (a b : Fin g → ImagQuadField d)
    (W : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → 𝓞 (ImagQuadField d)) :
    matsumotoThetaTerm d a b W n =
      let x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
      let nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
      let bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
      Complex.exp (↑Real.pi * Complex.I * (star x ⬝ᵥ (W *ᵥ x)) +
        2 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re) := by
  simp [matsumotoThetaTerm_def, hd4]

/-- Matsumoto's Hermitian theta series $\widecheck{\Theta}\begin{bmatrix} a \\ b \end{bmatrix}(W)$
over $n \in \mathfrak{O}_K^g$. -/
noncomputable def matsumotoTheta (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  ∑' n, matsumotoThetaTerm d a b W n

/-- Definitional unfolding of `matsumotoTheta`. -/
theorem matsumotoTheta_def (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ) :
    matsumotoTheta d a b W = ∑' n, matsumotoThetaTerm d a b W n := by
  unfold matsumotoTheta; rfl

end Definitions

/-! ### 2. Uniform Positive Coercivity, Gaussian Majorant, and Convergence -/

section Convergence

private lemma re_trace_conjTranspose_mul_mul_mul_pos {g h : ℕ}
    {Y : Matrix (Fin g) (Fin g) ℂ} (hY : Y.PosDef)
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {X : Matrix (Fin g) (Fin h) ℂ} (hX : X ≠ 0) :
    0 < (Matrix.trace (Xᴴ * Y * X * P)).re := by
  let U : Matrix (Fin h) (Fin h) ℂ :=
    (hP.isHermitian.eigenvectorUnitary : Matrix (Fin h) (Fin h) ℂ)
  let γ : Fin h → ℝ := hP.isHermitian.eigenvalues
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
  have hP_eq : P = U * Matrix.diagonal (Complex.ofReal ∘ γ) * Uᴴ := by
    simpa [U, γ, Matrix.star_eq_conjTranspose] using hP.isHermitian.spectral_theorem
  let Z : Matrix (Fin g) (Fin h) ℂ := X * U
  have hZ_ne : Z ≠ 0 := fun hZ0 ↦ hX (by
    calc X = X * (U * Uᴴ) := by rw [hU_mul, Matrix.mul_one]
    _ = Z * Uᴴ := (Matrix.mul_assoc X U Uᴴ).symm
    _ = 0 := by rw [hZ0, Matrix.zero_mul])
  have htr : Matrix.trace (Xᴴ * Y * X * P) =
      Matrix.trace (Zᴴ * Y * Z * Matrix.diagonal (Complex.ofReal ∘ γ)) := by
    rw [hP_eq]
    calc Matrix.trace (Xᴴ * Y * X * (U * Matrix.diagonal (Complex.ofReal ∘ γ) * Uᴴ))
        = Matrix.trace ((Xᴴ * Y * X * (U * Matrix.diagonal (Complex.ofReal ∘ γ))) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (Xᴴ * Y * X * (U * Matrix.diagonal (Complex.ofReal ∘ γ)))) :=
          Matrix.trace_mul_comm _ Uᴴ
      _ = Matrix.trace (Zᴴ * Y * Z * Matrix.diagonal (Complex.ofReal ∘ γ)) := by
          simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hdiag : (Matrix.trace (Zᴴ * Y * Z * Matrix.diagonal (Complex.ofReal ∘ γ))).re =
      ∑ j : Fin h, γ j * (star (fun i ↦ Z i j) ⬝ᵥ (Y *ᵥ fun i ↦ Z i j)).re := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : (Zᴴ * Y * Z) j j = star (fun i ↦ Z i j) ⬝ᵥ (Y *ᵥ fun i ↦ Z i j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hentry, mul_comm]
    simp
  rw [htr, hdiag]
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, Z i j ≠ 0 := by
    by_contra! h0
    exact hZ_ne (Matrix.ext h0)
  have hcol_ne : (fun i ↦ Z i j₀) ≠ 0 := fun hc ↦ hij₀ (congrFun hc i₀)
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hP.eigenvalues_pos j).le
    (hY.posSemidef.re_dotProduct_nonneg _)) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  exact mul_pos (hP.eigenvalues_pos j₀) (hY.re_dotProduct_pos hcol_ne)

/-- **Uniform positive coercivity on compact subsets of $\mathbb{H}_{\mathrm{I}}^{(g)}$**: for
positive-definite $P$ and any compact $K \subseteq \mathbb{H}_{\mathrm{I}}^{(g)}$, there exists a
uniform constant $c > 0$ such that $\mathrm{Re}\,\mathrm{Tr}(X^H (\mathrm{Im}_H W) X P) \ge c
\sum_{i,j} \|X_{ij}\|^2$ for all $W \in K$ and $X \in \mathrm{Mat}(g, h; \mathbb{C})$. -/
theorem exists_pos_forall_mem_isCompact_le_re_trace {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {K : Set (Matrix (Fin g) (Fin g) ℂ)} (hK : IsCompact K)
    (hK_sub : K ⊆ Matrix.hermitianUpperHalfSpace (Fin g)) :
    ∃ c : ℝ, 0 < c ∧ ∀ W ∈ K, ∀ X : Matrix (Fin g) (Fin h) ℂ,
      c * (∑ i : Fin g, ∑ j : Fin h, ‖X i j‖ ^ 2) ≤
        (Matrix.trace (Xᴴ * W.hermitianIm * X * P)).re := by
  by_cases hKne : K.Nonempty
  · by_cases hgh : Nonempty (Fin g × Fin h)
    · obtain ⟨⟨i₁, j₁⟩⟩ := hgh
      let toMat : (Fin g × Fin h → ℂ) → Matrix (Fin g) (Fin h) ℂ :=
        fun u ↦ Matrix.of fun i j ↦ u (i, j)
      let q : Matrix (Fin g) (Fin g) ℂ × (Fin g × Fin h → ℂ) → ℝ :=
        fun p ↦ (Matrix.trace ((toMat p.2)ᴴ * p.1.hermitianIm * toMat p.2 * P)).re
      have hq_cont : Continuous q := by
        simp only [q, toMat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.hermitianIm_apply, Matrix.of_apply]
        fun_prop
      let S : Set (Fin g × Fin h → ℂ) := Metric.sphere (0 : Fin g × Fin h → ℂ) 1
      let u₁ : Fin g × Fin h → ℂ := fun _ ↦ 1
      have hu₁_norm : ‖u₁‖ = 1 :=
        le_antisymm
          ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [u₁])
          (by simpa [u₁] using norm_le_pi_norm u₁ (i₁, j₁))
      have hSne : S.Nonempty := ⟨u₁, by simp [S, hu₁_norm]⟩
      have hKS_comp : IsCompact (K ×ˢ S) :=
        hK.prod (isCompact_sphere (0 : Fin g × Fin h → ℂ) 1)
      obtain ⟨⟨W₀, u₀⟩, ⟨hW₀K, hu₀S⟩, hmin⟩ :=
        hKS_comp.exists_isMinOn (hKne.prod hSne) hq_cont.continuousOn
      have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
      have htoMat_u₀ : toMat u₀ ≠ 0 := fun h0 ↦ by
        have hu0 : u₀ = 0 := funext fun ⟨i, j⟩ ↦
          congrArg (fun M : Matrix (Fin g) (Fin h) ℂ ↦ M i j) h0
        simp [hu0] at hu₀_norm
      have hc₀_pos : 0 < q (W₀, u₀) :=
        re_trace_conjTranspose_mul_mul_mul_pos
          (Matrix.mem_hermitianUpperHalfSpace_iff.mp (hK_sub hW₀K)).posDef_hermitianIm hP htoMat_u₀
      have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hg0 ↦ by
        subst hg0; exact Fin.elim0 i₁)
      have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hh0 ↦ by
        subst hh0; exact Fin.elim0 j₁)
      have hgh_pos : 0 < (g : ℝ) * (h : ℝ) := mul_pos hg_pos hh_pos
      refine ⟨q (W₀, u₀) / ((g : ℝ) * (h : ℝ)), div_pos hc₀_pos hgh_pos, fun W hWK X ↦ ?_⟩
      let u : Fin g × Fin h → ℂ := fun p ↦ X p.1 p.2
      have hsum_le : (∑ i : Fin g, ∑ j : Fin h, ‖X i j‖ ^ 2) ≤ ((g : ℝ) * (h : ℝ)) * ‖u‖ ^ 2 := by
        have hstep : ∀ i : Fin g, ∀ j : Fin h, ‖X i j‖ ^ 2 ≤ ‖u‖ ^ 2 := fun i j ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u (i, j)) 2
        calc (∑ i : Fin g, ∑ j : Fin h, ‖X i j‖ ^ 2)
            ≤ ∑ _ : Fin g, ∑ _ : Fin h, ‖u‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hstep i j
          _ = ((g : ℝ) * (h : ℝ)) * ‖u‖ ^ 2 := by simp [mul_assoc]
      have hlow : q (W₀, u₀) * ‖u‖ ^ 2 ≤ (Matrix.trace (Xᴴ * W.hermitianIm * X * P)).re := by
        by_cases hu : ‖u‖ = 0
        · have hX0 : X = 0 := by
            have hu0 : u = 0 := norm_eq_zero.mp hu
            exact Matrix.ext fun i j ↦ congrFun hu0 (i, j)
          simp [hu, hX0]
        · let u' : Fin g × Fin h → ℂ := ‖u‖⁻¹ • u
          have hu'S : u' ∈ S := by simp [S, u', norm_smul, inv_mul_cancel₀ hu]
          have hmin_u' : q (W₀, u₀) ≤ q (W, u') := hmin ⟨hWK, hu'S⟩
          have hX_eq : X = (‖u‖ : ℂ) • toMat u' := by
            ext i j
            simp only [toMat, u', u, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
              Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
            rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu), one_mul]
          have hscale : (Matrix.trace (Xᴴ * W.hermitianIm * X * P)).re = ‖u‖ ^ 2 * q (W, u') := by
            rw [hX_eq]
            simp only [q, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
              ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero]
            ring
          rw [hscale, mul_comm]
          exact mul_le_mul_of_nonneg_left hmin_u' (sq_nonneg ‖u‖)
      calc (q (W₀, u₀) / ((g : ℝ) * (h : ℝ))) * (∑ i : Fin g, ∑ j : Fin h, ‖X i j‖ ^ 2)
          ≤ (q (W₀, u₀) / ((g : ℝ) * (h : ℝ))) * (((g : ℝ) * (h : ℝ)) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (div_pos hc₀_pos hgh_pos).le
        _ = q (W₀, u₀) * ‖u‖ ^ 2 := by field_simp [hgh_pos.ne']
        _ ≤ (Matrix.trace (Xᴴ * W.hermitianIm * X * P)).re := hlow
    · refine ⟨1, zero_lt_one, fun W _ X ↦ ?_⟩
      have : IsEmpty (Fin g × Fin h) := not_nonempty_iff.mp hgh
      have hX0 : X = 0 := Matrix.ext fun i j ↦ (IsEmpty.false (i, j)).elim
      subst hX0
      simp
  · refine ⟨1, zero_lt_one, fun W hWK _ ↦ (hKne ⟨W, hWK⟩).elim⟩

/-- Explicit Gaussian majorant on $\mathrm{Mat}(g, h; \mathfrak{O}_K)$ with decay parameter $c$:
$N \mapsto \exp\bigl(-c \sum_{i, j} \|(N_{ij} + A_{0,ij})_{\mathbb{C}}\|^2\bigr)$. -/
noncomputable def thetaGaussianMajorant (d : ℕ) [NeZero d] {g h : ℕ}
    (A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (c : ℝ)
    (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) : ℝ :=
  Real.exp (-c * ∑ i : Fin g, ∑ j : Fin h,
    ‖imagQuadToComplex d ((N i j : ImagQuadField d) + A₀ i j)‖ ^ 2)

/-- Definitional unfolding of `thetaGaussianMajorant`. -/
theorem thetaGaussianMajorant_def (d : ℕ) [NeZero d] {g h : ℕ}
    (A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (c : ℝ) :
    thetaGaussianMajorant d A₀ c = fun N ↦
      Real.exp (-c * ∑ i : Fin g, ∑ j : Fin h,
        ‖imagQuadToComplex d ((N i j : ImagQuadField d) + A₀ i j)‖ ^ 2) := by
  unfold thetaGaussianMajorant; rfl

@[simp, grind =] theorem thetaGaussianMajorant_apply (d : ℕ) [NeZero d] {g h : ℕ}
    (A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (c : ℝ)
    (N : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) :
    thetaGaussianMajorant d A₀ c N =
      Real.exp (-c * ∑ i : Fin g, ∑ j : Fin h,
        ‖imagQuadToComplex d ((N i j : ImagQuadField d) + A₀ i j)‖ ^ 2) := by
  unfold thetaGaussianMajorant; rfl

private lemma summable_exp_neg_quad_int {c α : ℝ} (hc : 0 < c) (hα : α ≠ 0) (r : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-c * (α * (m : ℝ) + r) ^ 2) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hrate : 0 < c * (α ^ 2 / 2) := by positivity
  have hdom := (TauCeti.summable_exp_neg_mul_abs_int hrate).mul_left (Real.exp (c * r ^ 2))
  refine hdom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun m ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hcast_abs : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
        exact_mod_cast this
      nlinarith [abs_nonneg (m : ℝ), sq_abs (m : ℝ)]
  have hquad : (α ^ 2 / 2) * (m : ℝ) ^ 2 - r ^ 2 ≤ (α * (m : ℝ) + r) ^ 2 := by
    nlinarith [sq_nonneg (α * (m : ℝ) + 2 * r)]
  have hmul1 : c * ((α ^ 2 / 2) * |(m : ℝ)|) ≤ c * ((α ^ 2 / 2) * (m : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcast_abs (by positivity)) hc.le
  have hmul2 : c * ((α ^ 2 / 2) * (m : ℝ) ^ 2 - r ^ 2) ≤ c * (α * (m : ℝ) + r) ^ 2 :=
    mul_le_mul_of_nonneg_left hquad hc.le
  linarith

private lemma exists_two_re_and_im_int_of_mem_ringOfIntegers {d : ℕ} [NeZero d]
    (z : 𝓞 (ImagQuadField d)) :
    (∃ m : ℤ, (m : ℚ) = 2 * (z : ImagQuadField d).re) ∧
      (∃ n : ℤ, (n : ℚ) = -2 * (d : ℚ) * (z : ImagQuadField d).im) := by
  have hz : IsIntegral ℤ (z : ImagQuadField d) := RingOfIntegers.isIntegral_coe z
  have hω : IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField d) :=
    ⟨X ^ 2 + C (d : ℤ), monic_X_pow_add_C (d : ℤ) two_ne_zero, by ext <;> simp [sq]⟩
  have htr1 : IsIntegral ℤ
      (algebraMap ℚ (ImagQuadField d) (2 * (z : ImagQuadField d).re)) := by
    have heq : algebraMap ℚ (ImagQuadField d) (2 * (z : ImagQuadField d).re) =
        (z : ImagQuadField d) + star (z : ImagQuadField d) := by
      ext <;> simp; ring
    rw [heq]
    exact hz.add (isIntegral_star_iff.mpr hz)
  have htr2 : IsIntegral ℤ
      (algebraMap ℚ (ImagQuadField d) (-2 * (d : ℚ) * (z : ImagQuadField d).im)) := by
    let w : ImagQuadField d := (z : ImagQuadField d) * QuadraticAlgebra.omega
    have hw : IsIntegral ℤ w := hz.mul hω
    have heq : algebraMap ℚ (ImagQuadField d) (-2 * (d : ℚ) * (z : ImagQuadField d).im) =
        w + star w := by
      ext <;> simp [w]; ring
    rw [heq]
    exact hw.add (isIntegral_star_iff.mpr hw)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (ImagQuadField d))
      (FaithfulSMul.algebraMap_injective ℚ (ImagQuadField d))).mp htr1)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ (ImagQuadField d))
      (FaithfulSMul.algebraMap_injective ℚ (ImagQuadField d))).mp htr2)
  exact ⟨⟨m, by simpa using hm⟩, ⟨n, by simpa using hn⟩⟩

private lemma summable_exp_neg_imagQuad_scalar (d : ℕ) [NeZero d] {c : ℝ} (hc : 0 < c)
    (a : ImagQuadField d) :
    Summable fun z : 𝓞 (ImagQuadField d) ↦
      Real.exp (-c * ‖imagQuadToComplex d ((z : ImagQuadField d) + a)‖ ^ 2) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdQ_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  let coord (z : 𝓞 (ImagQuadField d)) : ℤ × ℤ :=
    ((exists_two_re_and_im_int_of_mem_ringOfIntegers z).1.choose,
      (exists_two_re_and_im_int_of_mem_ringOfIntegers z).2.choose)
  have hcoord_re : ∀ z : 𝓞 (ImagQuadField d),
      ((coord z).1 : ℚ) = 2 * (z : ImagQuadField d).re := fun z ↦
    (exists_two_re_and_im_int_of_mem_ringOfIntegers z).1.choose_spec
  have hcoord_im : ∀ z : 𝓞 (ImagQuadField d),
      ((coord z).2 : ℚ) = -2 * (d : ℚ) * (z : ImagQuadField d).im := fun z ↦
    (exists_two_re_and_im_int_of_mem_ringOfIntegers z).2.choose_spec
  have hcoord_inj : Function.Injective coord := fun z₁ z₂ h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hre_eq : ((coord z₁).1 : ℚ) = ((coord z₂).1 : ℚ) := by exact_mod_cast h1
    have him_eq : ((coord z₁).2 : ℚ) = ((coord z₂).2 : ℚ) := by exact_mod_cast h2
    rw [hcoord_re, hcoord_re] at hre_eq
    rw [hcoord_im, hcoord_im] at him_eq
    apply RingOfIntegers.ext
    ext
    · linarith
    · exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℚ) ≠ 0) hdQ_ne)
        (by simpa [mul_assoc] using him_eq)
  let f₁ : ℤ → ℝ := fun m ↦ Real.exp (-c * ((2⁻¹ : ℝ) * (m : ℝ) + (a.re : ℝ)) ^ 2)
  let f₂ : ℤ → ℝ := fun n ↦
    Real.exp (-c * ((-(2 * Real.sqrt d)⁻¹) * (n : ℝ) + Real.sqrt d * (a.im : ℝ)) ^ 2)
  have hf₁ : Summable fun m ↦ ‖f₁ m‖ := by
    simpa only [f₁, Real.norm_of_nonneg (Real.exp_pos _).le] using
      summable_exp_neg_quad_int hc (by norm_num) (a.re : ℝ)
  have hf₂ : Summable fun n ↦ ‖f₂ n‖ := by
    have hα_ne : -(2 * Real.sqrt d)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
    simpa only [f₂, Real.norm_of_nonneg (Real.exp_pos _).le] using
      summable_exp_neg_quad_int hc hα_ne (Real.sqrt d * (a.im : ℝ))
  have hprod : Summable fun p : ℤ × ℤ ↦ f₁ p.1 * f₂ p.2 :=
    summable_mul_of_summable_norm hf₁ hf₂
  refine (hprod.comp_injective hcoord_inj).congr fun z ↦ ?_
  dsimp only [Function.comp_apply, f₁, f₂]
  rw [← Real.exp_add, norm_sq_imagQuadToComplex, QuadraticAlgebra.norm_def]
  congr 1
  have hreR : ((z : ImagQuadField d).re : ℝ) = (2⁻¹ : ℝ) * ((coord z).1 : ℝ) := by
    have hq : ((coord z).1 : ℝ) = 2 * ((z : ImagQuadField d).re : ℝ) := by
      exact_mod_cast hcoord_re z
    linarith
  have himR : ((z : ImagQuadField d).im : ℝ) = -(2 * (d : ℝ))⁻¹ * ((coord z).2 : ℝ) := by
    have hq : ((coord z).2 : ℝ) = -2 * (d : ℝ) * ((z : ImagQuadField d).im : ℝ) := by
      exact_mod_cast hcoord_im z
    field_simp [hd_pos.ne'] at hq ⊢
    linarith
  set s : ℝ := Real.sqrt d
  have hsqd : s * s = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast, hreR, himR]
  have him_sq : (-(2 * s)⁻¹ * ((coord z).2 : ℝ) + s * (a.im : ℝ)) ^ 2 =
      (d : ℝ) * (-(2 * (d : ℝ))⁻¹ * ((coord z).2 : ℝ) + (a.im : ℝ)) ^ 2 := by
    have hfactor : -(2 * s)⁻¹ * ((coord z).2 : ℝ) + s * (a.im : ℝ) =
        s * (-(2 * (d : ℝ))⁻¹ * ((coord z).2 : ℝ) + (a.im : ℝ)) := by
      rw [← hsqd]
      field_simp [hsqrt_pos.ne']
    rw [hfactor, mul_pow, sq s, hsqd]
  rw [him_sq]
  ring

private lemma summable_exp_neg_imagQuad_vec (d : ℕ) [NeZero d] {c : ℝ} (hc : 0 < c) :
    ∀ (k : ℕ) (A : Fin k → ImagQuadField d),
      Summable fun v : Fin k → 𝓞 (ImagQuadField d) ↦
        Real.exp (-c * ∑ l : Fin k, ‖imagQuadToComplex d ((v l : ImagQuadField d) + A l)‖ ^ 2)
  | 0, _ => Summable.of_finite
  | k + 1, A => by
    let e : (𝓞 (ImagQuadField d) × (Fin k → 𝓞 (ImagQuadField d))) ≃
        (Fin (k + 1) → 𝓞 (ImagQuadField d)) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun p ↦ by simp
        right_inv := fun v ↦ Fin.cons_self_tail v }
    have hs₁ : Summable fun z : 𝓞 (ImagQuadField d) ↦
        ‖Real.exp (-c * ‖imagQuadToComplex d ((z : ImagQuadField d) + A 0)‖ ^ 2)‖ := by
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using
        summable_exp_neg_imagQuad_scalar d hc (A 0)
    have hs₂ : Summable fun w : Fin k → 𝓞 (ImagQuadField d) ↦
        ‖Real.exp (-c * ∑ l : Fin k,
          ‖imagQuadToComplex d ((w l : ImagQuadField d) + A l.succ)‖ ^ 2)‖ := by
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using
        summable_exp_neg_imagQuad_vec d hc k (fun l ↦ A l.succ)
    rw [← e.summable_iff]
    refine (summable_mul_of_summable_norm hs₁ hs₂).congr fun p ↦ ?_
    have he : e p = Fin.cons p.1 p.2 := rfl
    simp only [Function.comp_apply, he]
    rw [← Real.exp_add, Fin.sum_univ_succ, mul_add]
    simp

/-- For every $c > 0$, the Gaussian lattice majorant `thetaGaussianMajorant d A₀ c` is summable
over $\mathrm{Mat}(g, h; \mathfrak{O}_K)$. -/
theorem summable_thetaGaussianMajorant (d : ℕ) [NeZero d] {g h : ℕ}
    (A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) {c : ℝ} (hc : 0 < c) :
    Summable (thetaGaussianMajorant d A₀ c) := by
  let e : (Fin (g * h) → 𝓞 (ImagQuadField d)) ≃ Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
      invFun := fun N k ↦ N (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun v ↦ funext fun k ↦ by
        dsimp only
        rw [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun N ↦ Matrix.ext fun i j ↦ by simp }
  rw [← e.summable_iff]
  refine (summable_exp_neg_imagQuad_vec d hc (g * h)
    (fun k ↦ A₀ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).congr fun v ↦ ?_
  have he : ∀ i j, e v i j = v (finProdFinEquiv (i, j)) := fun _ _ ↦ rfl
  simp only [Function.comp_apply, thetaGaussianMajorant_apply, he]
  congr 2
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp

/-- **Uniform Gaussian majorant on compact subsets of $\mathbb{H}_{\mathrm{I}}^{(g)}$**: for
positive-definite $P$ and any compact subset $K \subseteq \mathbb{H}_{\mathrm{I}}^{(g)}$, there
exists a $W$-independent summable majorant $B : \mathrm{Mat}(g, h; \mathfrak{O}_K) \to \mathbb{R}$
bounding `‖hermitianThetaCharTerm d P A₀ B₀ W N‖` for all $W \in K$ and all $N$. -/
theorem exists_summable_majorant_hermitianThetaCharTerm_of_isCompact (d : ℕ) [NeZero d] {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {K : Set (Matrix (Fin g) (Fin g) ℂ)} (hK : IsCompact K)
    (hK_sub : K ⊆ Matrix.hermitianUpperHalfSpace (Fin g)) :
    ∃ B : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) → ℝ,
      Summable B ∧ ∀ W ∈ K, ∀ N, ‖hermitianThetaCharTerm d P A₀ B₀ W N‖ ≤ B N := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_forall_mem_isCompact_le_re_trace hP hK hK_sub
  refine ⟨thetaGaussianMajorant d A₀ (Real.pi * c),
    summable_thetaGaussianMajorant d A₀ (mul_pos Real.pi_pos hc), fun W hWK N ↦ ?_⟩
  rw [norm_hermitianThetaCharTerm d hP.isHermitian A₀ B₀ W N, thetaGaussianMajorant_apply]
  refine Real.exp_le_exp.mpr ?_
  set X : Matrix (Fin g) (Fin h) ℂ :=
    mapImagQuadComplex d (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)
  have hX_norm : (∑ i : Fin g, ∑ j : Fin h, ‖X i j‖ ^ 2) =
      ∑ i : Fin g, ∑ j : Fin h,
        ‖imagQuadToComplex d ((N i j : ImagQuadField d) + A₀ i j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [X, RingOfIntegers.coe_eq_algebraMap]
  have hle := hbound W hWK X
  rw [hX_norm] at hle
  have hπ : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hle hπ.le
  linarith

/-- Absolute summability of `hermitianThetaCharTerm` for positive-definite $P$ and
$W \in \mathbb{H}_{\mathrm{I}}^{(g)}$. -/
theorem summable_norm_hermitianThetaCharTerm (d : ℕ) [NeZero d] {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    Summable fun N ↦ ‖hermitianThetaCharTerm d P A₀ B₀ W N‖ := by
  have hsub : ({W} : Set (Matrix (Fin g) (Fin g) ℂ)) ⊆ Matrix.hermitianUpperHalfSpace (Fin g) :=
    Set.singleton_subset_iff.mpr (Matrix.mem_hermitianUpperHalfSpace_iff.mpr hW)
  obtain ⟨B, hB_sum, hB⟩ := exists_summable_majorant_hermitianThetaCharTerm_of_isCompact d hP A₀ B₀
    isCompact_singleton hsub
  exact hB_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ hB W rfl N)

/-- Summability of `hermitianThetaCharTerm` for positive-definite $P$ and
$W \in \mathbb{H}_{\mathrm{I}}^{(g)}$. -/
theorem summable_hermitianThetaCharTerm (d : ℕ) [NeZero d] {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    Summable (hermitianThetaCharTerm d P A₀ B₀ W) :=
  (summable_norm_hermitianThetaCharTerm d hP A₀ B₀ hW).of_norm

/-- **Uniform convergence on compact sets**: for positive-definite $P$ and any compact
$K \subseteq \mathbb{H}_{\mathrm{I}}^{(g)}$, the finite partial sums of
`hermitianThetaCharTerm d P A₀ B₀` converge uniformly on $K$ to `hermitianThetaChar d P A₀ B₀`. -/
theorem tendstoUniformlyOn_hermitianThetaCharTerm_of_isCompact (d : ℕ) [NeZero d] {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {K : Set (Matrix (Fin g) (Fin g) ℂ)} (hK : IsCompact K)
    (hK_sub : K ⊆ Matrix.hermitianUpperHalfSpace (Fin g)) :
    TendstoUniformlyOn
      (fun s : Finset (Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) ↦
        fun W ↦ ∑ N ∈ s, hermitianThetaCharTerm d P A₀ B₀ W N)
      (hermitianThetaChar d P A₀ B₀) Filter.atTop K := by
  obtain ⟨B, hB_sum, hB⟩ :=
    exists_summable_majorant_hermitianThetaCharTerm_of_isCompact d hP A₀ B₀ hK hK_sub
  simpa only [← hermitianThetaChar_def] using
    tendstoUniformlyOn_tsum hB_sum (fun N W hWK ↦ hB W hWK N)

/-- Continuity of `hermitianThetaChar d P A₀ B₀` on any compact subset of
$\mathbb{H}_{\mathrm{I}}^{(g)}$ when $P$ is positive definite. -/
theorem continuousOn_hermitianThetaChar_of_isCompact (d : ℕ) [NeZero d] {g h : ℕ}
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {K : Set (Matrix (Fin g) (Fin g) ℂ)} (hK : IsCompact K)
    (hK_sub : K ⊆ Matrix.hermitianUpperHalfSpace (Fin g)) :
    ContinuousOn (hermitianThetaChar d P A₀ B₀) K := by
  obtain ⟨B, hB_sum, hB⟩ :=
    exists_summable_majorant_hermitianThetaCharTerm_of_isCompact d hP A₀ B₀ hK hK_sub
  have hcont : ∀ N, Continuous (fun W ↦ hermitianThetaCharTerm d P A₀ B₀ W N) := fun N ↦ by
    simp only [hermitianThetaCharTerm_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  simpa only [← hermitianThetaChar_def] using
    continuousOn_tsum (fun N ↦ (hcont N).continuousOn) hB_sum (fun N W hWK ↦ hB W hWK N)

private def finOneColEquiv (α : Type*) (g : ℕ) : (Fin g → α) ≃ Matrix (Fin g) (Fin 1) α where
  toFun v := Matrix.of fun i _ ↦ v i
  invFun M i := M i 0
  left_inv _ := rfl
  right_inv M := Matrix.ext fun i j ↦ by rw [Fin.eq_zero j]; rfl

@[simp] private lemma finOneColEquiv_apply {α : Type*} {g : ℕ} (v : Fin g → α) (i : Fin g)
    (j : Fin 1) : finOneColEquiv α g v i j = v i := rfl

private lemma hermitianThetaCharTerm_fin_one_smul_eq (d : ℕ) [NeZero d] {g : ℕ} (c : ℂ)
    (A₀ B₀ : Matrix (Fin g) (Fin 1) (ImagQuadField d)) (W : Matrix (Fin g) (Fin g) ℂ)
    (N : Matrix (Fin g) (Fin 1) (𝓞 (ImagQuadField d))) :
    hermitianThetaCharTerm d (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) A₀ B₀ W N =
      hermitianThetaVecTerm d (fun i ↦ A₀ i 0) (fun i ↦ B₀ i 0) (c • W) (fun i ↦ N i 0) := by
  rw [hermitianThetaCharTerm_def, hermitianThetaVecTerm_def]
  dsimp only
  congr 1
  congr 1
  · congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, mapImagQuadComplex_apply,
      Matrix.add_apply, Matrix.map_apply, RingOfIntegers.coe_eq_algebraMap, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    congr 1
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct,
      RingOfIntegers.coe_eq_algebraMap]

/-- Absolute summability of `hermitianThetaVecTerm` for $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$. -/
theorem summable_norm_hermitianThetaVecTerm (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) {W : Matrix (Fin g) (Fin g) ℂ}
    (hW : W.IsHermitianUpperHalf) :
    Summable fun n ↦ ‖hermitianThetaVecTerm d a b W n‖ := by
  let A₀ : Matrix (Fin g) (Fin 1) (ImagQuadField d) := finOneColEquiv _ g a
  let B₀ : Matrix (Fin g) (Fin 1) (ImagQuadField d) := finOneColEquiv _ g b
  have hsum := (finOneColEquiv (𝓞 (ImagQuadField d)) g).summable_iff.mpr
    (summable_norm_hermitianThetaCharTerm d (Matrix.PosDef.one (n := Fin 1)) A₀ B₀ hW)
  refine hsum.congr fun n ↦ ?_
  have hterm := hermitianThetaCharTerm_fin_one_smul_eq d 1 A₀ B₀ W
    (finOneColEquiv (𝓞 (ImagQuadField d)) g n)
  simpa [A₀, B₀] using congrArg norm hterm

/-- Summability of `hermitianThetaVecTerm` for $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$. -/
theorem summable_hermitianThetaVecTerm (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) {W : Matrix (Fin g) (Fin g) ℂ}
    (hW : W.IsHermitianUpperHalf) :
    Summable (hermitianThetaVecTerm d a b W) :=
  (summable_norm_hermitianThetaVecTerm d a b hW).of_norm

/-- Absolute summability of `matsumotoThetaTerm` for $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$. -/
theorem summable_norm_matsumotoThetaTerm (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) {W : Matrix (Fin g) (Fin g) ℂ}
    (hW : W.IsHermitianUpperHalf) :
    Summable fun n ↦ ‖matsumotoThetaTerm d a b W n‖ := by
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · have hW2 : (((2 : ℝ) : ℂ) • W).IsHermitianUpperHalf := hW.pos_real_smul zero_lt_two
    refine (summable_norm_hermitianThetaVecTerm d a 0 hW2).congr fun n ↦ ?_
    rw [matsumotoThetaTerm_of_mod_four_eq_one hd4, norm_hermitianThetaVecTerm, Complex.norm_exp]
    congr 1
    set x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
    set nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
    set bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
    have h2 : (((2 : ℝ) : ℂ) • W) = (2 : ℂ) • W := by norm_num
    have hre1 : (↑Real.pi * Complex.I * (star x ⬝ᵥ (((2 : ℂ) • W) *ᵥ x))).re =
        -Real.pi * (star x ⬝ᵥ (((2 : ℂ) • W) *ᵥ x)).im := by simp [mul_assoc]
    have hre2 : (4 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re).re = 0 := by simp [mul_assoc]
    rw [h2, ← Matrix.im_star_dotProduct_mulVec, Complex.add_re, hre1, hre2, add_zero]
  · refine (summable_norm_hermitianThetaVecTerm d a 0 hW).congr fun n ↦ ?_
    rw [matsumotoThetaTerm_of_mod_four_ne_one hd4, norm_hermitianThetaVecTerm, Complex.norm_exp]
    congr 1
    set x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
    set nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
    set bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
    have hre1 : (↑Real.pi * Complex.I * (star x ⬝ᵥ (W *ᵥ x))).re =
        -Real.pi * (star x ⬝ᵥ (W *ᵥ x)).im := by simp [mul_assoc]
    have hre2 : (2 * ↑Real.pi * Complex.I * ↑(star nℂ ⬝ᵥ bℂ).re).re = 0 := by simp [mul_assoc]
    rw [← Matrix.im_star_dotProduct_mulVec, Complex.add_re, hre1, hre2, add_zero]

/-- Summability of `matsumotoThetaTerm` for $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$. -/
theorem summable_matsumotoThetaTerm (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) {W : Matrix (Fin g) (Fin g) ℂ}
    (hW : W.IsHermitianUpperHalf) :
    Summable (matsumotoThetaTerm d a b W) :=
  (summable_norm_matsumotoThetaTerm d a b hW).of_norm

end Convergence

/-! ### 3. Degenerate Evaluation, Characteristic Shifts, Unit Invariance, and Matsumoto Bridge -/

section SymmetriesAndMatsumoto

/-- Degenerate $h = 0$ evaluation: the unique empty matrix summand evaluates to $1$, so
`hermitianThetaChar d P A₀ B₀ W = 1`. -/
@[simp, grind =] theorem hermitianThetaChar_zero_cols (d : ℕ) [NeZero d] {g : ℕ}
    (P : Matrix (Fin 0) (Fin 0) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin 0) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d P A₀ B₀ W = 1 := by
  have : Unique (Matrix (Fin g) (Fin 0) (𝓞 (ImagQuadField d))) :=
    { default := 0
      uniq := fun M ↦ Matrix.ext fun _ j ↦ Fin.elim0 j }
  rw [hermitianThetaChar_def, tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
    hermitianThetaCharTerm_zero_cols]

/-- Right integral matrix shift invariance of `hermitianThetaChar`: shifting $A_0$ by any
$N_0 \in \mathrm{Mat}(g, h; \mathfrak{O}_K)$ leaves $\Theta^P\begin{bmatrix} A_0 \\ B_0
\end{bmatrix}(W)$ unchanged. -/
theorem hermitianThetaChar_add_intMat (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {N₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)} (hN₀ : N₀ ∈ intMatAddSubgroup d g h)
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d P (A₀ + N₀) B₀ W = hermitianThetaChar d P A₀ B₀ W := by
  let M₀ : Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) := (intMatAddEquiv d g h).symm ⟨N₀, hN₀⟩
  have hM₀ : M₀.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) = N₀ :=
    Matrix.ext fun i j ↦ by
      simpa only [M₀, Matrix.map_apply, ← RingOfIntegers.coe_eq_algebraMap] using
        coe_intMatAddEquiv_symm_apply_entry d g h ⟨N₀, hN₀⟩ i j
  rw [← hM₀, hermitianThetaChar_def, hermitianThetaChar_def]
  simp_rw [hermitianThetaCharTerm_add_map_algebraMap]
  exact (Equiv.addRight M₀).tsum_eq (hermitianThetaCharTerm d P A₀ B₀ W)

/-- Left integral matrix shift invariance of `hermitianThetaChar`. -/
theorem hermitianThetaChar_intMat_add (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {N₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)} (hN₀ : N₀ ∈ intMatAddSubgroup d g h)
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d P (N₀ + A₀) B₀ W = hermitianThetaChar d P A₀ B₀ W := by
  rw [add_comm N₀ A₀, hermitianThetaChar_add_intMat d P A₀ B₀ hN₀ W]

/-- Integral vector shift invariance $\Theta\begin{bmatrix} a + \nu \\ b \end{bmatrix}(W) =
\Theta\begin{bmatrix} a \\ b \end{bmatrix}(W)$ for $\nu \in \mathfrak{O}_K^g$. -/
theorem hermitianThetaVec_add_int (d : ℕ) [NeZero d] {g : ℕ}
    (a b : Fin g → ImagQuadField d) (ν : Fin g → 𝓞 (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec d (a + fun i ↦ (ν i : ImagQuadField d)) b W =
      hermitianThetaVec d a b W := by
  rw [hermitianThetaVec_def, hermitianThetaVec_def]
  simp_rw [hermitianThetaVecTerm_add_coe]
  exact (Equiv.addRight ν).tsum_eq (hermitianThetaVecTerm d a b W)

/-- Unit invariance $\Theta\begin{bmatrix} u a \\ u b \end{bmatrix}(W) =
\Theta\begin{bmatrix} a \\ b \end{bmatrix}(W)$ for every unit $u \in \mathfrak{O}_K^\times$. -/
theorem hermitianThetaVec_unit_smul (d : ℕ) [NeZero d] {g : ℕ}
    (u : (𝓞 (ImagQuadField d))ˣ) (a b : Fin g → ImagQuadField d)
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec d (((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) • a)
        (((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) • b) W =
      hermitianThetaVec d a b W := by
  let uℂ : ℂ := imagQuadToComplex d ((u : 𝓞 (ImagQuadField d)) : ImagQuadField d)
  have hstar_mul : star uℂ * uℂ = 1 := by
    rw [mul_comm, ← imagQuadToComplex_star, ← map_mul, mul_star_coe_unit_eq_one, map_one]
  let e : (Fin g → 𝓞 (ImagQuadField d)) ≃ (Fin g → 𝓞 (ImagQuadField d)) :=
    { toFun := fun n i ↦ (u : 𝓞 (ImagQuadField d)) * n i
      invFun := fun n i ↦ (↑u⁻¹ : 𝓞 (ImagQuadField d)) * n i
      left_inv := fun n ↦ funext fun i ↦ by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun n ↦ funext fun i ↦ by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
  have he : ∀ n i, e n i = (u : 𝓞 (ImagQuadField d)) * n i := fun _ _ ↦ rfl
  rw [hermitianThetaVec_def, hermitianThetaVec_def, ← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [hermitianThetaVecTerm_def, hermitianThetaVecTerm_def]
  simp only [he]
  set x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
  set bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
  have hx' : (fun i ↦ imagQuadToComplex d
      ((((u : 𝓞 (ImagQuadField d)) * n i : 𝓞 (ImagQuadField d)) : ImagQuadField d) +
        ((((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) • a) i))) = uℂ • x := by
    ext i
    simp [uℂ, x, mul_add]
  have hb' : (fun i ↦ imagQuadToComplex d
      ((((u : 𝓞 (ImagQuadField d)) : ImagQuadField d) • b) i)) = uℂ • bℂ := by
    ext i
    simp [uℂ, bℂ]
  have hquad : star (uℂ • x) ⬝ᵥ (W *ᵥ (uℂ • x)) = star x ⬝ᵥ (W *ᵥ x) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hstar_mul, one_mul]
  have hlin : star (uℂ • x) ⬝ᵥ (uℂ • bℂ) = star x ⬝ᵥ bℂ := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hstar_mul, one_mul]
  rw [hx', hb', hquad, hlin]

private lemma re_dotProduct_imagQuadToComplex (d : ℕ) {g : ℕ}
    (u v : Fin g → ImagQuadField d) :
    (star (fun i ↦ imagQuadToComplex d (u i)) ⬝ᵥ fun i ↦ imagQuadToComplex d (v i)).re =
      (((∑ i, star (u i) * v i).re : ℚ) : ℝ) := by
  have hdot : (star (fun i ↦ imagQuadToComplex d (u i)) ⬝ᵥ fun i ↦ imagQuadToComplex d (v i)) =
      imagQuadToComplex d (∑ i, star (u i) * v i) := by
    simp [dotProduct, map_sum]
  rw [hdot, re_imagQuadToComplex]

/-- Conversion between `hermitianThetaVec` and `matsumotoTheta` when $-d \not\equiv 1 \pmod{4}$:
$$\Theta\begin{bmatrix} a \\ b \end{bmatrix}(W) =
\exp\Bigl(2\pi i\,\mathrm{Re}\bigl({}^t\overline{a} b\bigr)\Bigr)
\widecheck{\Theta}\begin{bmatrix} a \\ b \end{bmatrix}(W).$$ -/
theorem hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one {d : ℕ} [NeZero d] {g : ℕ}
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (a b : Fin g → ImagQuadField d) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec d a b W =
      Complex.exp (2 * ↑Real.pi * Complex.I * (((∑ i, (star (a i) * b i)).re : ℚ) : ℂ)) *
        matsumotoTheta d a b W := by
  rw [hermitianThetaVec_def, matsumotoTheta_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hermitianThetaVecTerm_def, matsumotoThetaTerm_of_mod_four_ne_one hd4]
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  set nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
  set aℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (a i)
  set bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
  have hx : (fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)) = nℂ + aℂ := by
    ext i; simp [nℂ, aℂ]
  have hlin : (star (nℂ + aℂ) ⬝ᵥ bℂ).re =
      (star nℂ ⬝ᵥ bℂ).re + (((∑ i, star (a i) * b i).re : ℚ) : ℝ) := by
    rw [star_add, add_dotProduct, Complex.add_re, re_dotProduct_imagQuadToComplex d a b]
  rw [hx, hlin, Complex.ofReal_add, Complex.ofReal_ratCast]
  ring

/-- Conversion between `hermitianThetaVec` and `matsumotoTheta` when $-d \equiv 1 \pmod{4}$:
$$\Theta\begin{bmatrix} a \\ 2 b \end{bmatrix}(2 W) =
\exp\Bigl(4\pi i\,\mathrm{Re}\bigl({}^t\overline{a} b\bigr)\Bigr)
\widecheck{\Theta}\begin{bmatrix} a \\ b \end{bmatrix}(W).$$ -/
theorem hermitianThetaVec_two_smul_eq_exp_mul_matsumotoTheta_of_mod_four_eq_one {d : ℕ}
    [NeZero d] {g : ℕ} (hd4 : (-(d : ℤ)) % 4 = 1) (a b : Fin g → ImagQuadField d)
    (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec d a ((2 : ImagQuadField d) • b) ((2 : ℂ) • W) =
      Complex.exp (4 * ↑Real.pi * Complex.I * (((∑ i, (star (a i) * b i)).re : ℚ) : ℂ)) *
        matsumotoTheta d a b W := by
  rw [hermitianThetaVec_def, matsumotoTheta_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hermitianThetaVecTerm_def, matsumotoThetaTerm_of_mod_four_eq_one hd4]
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  set nℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (n i : ImagQuadField d)
  set aℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (a i)
  set bℂ : Fin g → ℂ := fun i ↦ imagQuadToComplex d (b i)
  have hx : (fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)) = nℂ + aℂ := by
    ext i; simp [nℂ, aℂ]
  have hb2 : (fun i ↦ imagQuadToComplex d (((2 : ImagQuadField d) • b) i)) = (2 : ℂ) • bℂ := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat, bℂ]
  have hlin : (star (nℂ + aℂ) ⬝ᵥ ((2 : ℂ) • bℂ)).re =
      2 * (star nℂ ⬝ᵥ bℂ).re + 2 * (((∑ i, star (a i) * b i).re : ℚ) : ℝ) := by
    rw [dotProduct_smul, smul_eq_mul, star_add, add_dotProduct, mul_add, Complex.add_re]
    have h2n : ((2 : ℂ) * (star nℂ ⬝ᵥ bℂ)).re = 2 * (star nℂ ⬝ᵥ bℂ).re := by simp
    have h2a : ((2 : ℂ) * (star aℂ ⬝ᵥ bℂ)).re = 2 * (star aℂ ⬝ᵥ bℂ).re := by simp
    rw [h2n, h2a, re_dotProduct_imagQuadToComplex d a b]
  rw [hx, hb2, hlin, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_ratCast]
  ring

end SymmetriesAndMatsumoto

/-! ### 4. Column, Diagonal, and Block-Diagonal Product Factorizations -/

section Factorizations

/-- Scalar $1 \times 1$ matrix-characteristic theta reduction:
`hermitianThetaChar d (c • 1) A₀ B₀ W = hermitianThetaVec d (A₀ · 0) (B₀ · 0) (c • W)`. -/
theorem hermitianThetaChar_fin_one_smul (d : ℕ) [NeZero d] {g : ℕ} (c : ℂ)
    (A₀ B₀ : Matrix (Fin g) (Fin 1) (ImagQuadField d)) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) A₀ B₀ W =
      hermitianThetaVec d (fun i ↦ A₀ i 0) (fun i ↦ B₀ i 0) (c • W) := by
  rw [hermitianThetaChar_def, hermitianThetaVec_def,
    ← (finOneColEquiv (𝓞 (ImagQuadField d)) g).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simpa using
    hermitianThetaCharTerm_fin_one_smul_eq d c A₀ B₀ W (finOneColEquiv (𝓞 (ImagQuadField d)) g n)

/-- Single-column reduction ($h = 1, P = I_1$):
$\Theta^{I_1}\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W) =
\Theta\begin{bmatrix} a_1 \\ b_1 \end{bmatrix}(W)$. -/
theorem hermitianThetaChar_fin_one (d : ℕ) [NeZero d] {g : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin 1) (ImagQuadField d)) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d (1 : Matrix (Fin 1) (Fin 1) ℂ) A₀ B₀ W =
      hermitianThetaVec d (fun i ↦ A₀ i 0) (fun i ↦ B₀ i 0) W := by
  simpa using hermitianThetaChar_fin_one_smul d 1 A₀ B₀ W

private def splitColsEquiv (α : Type*) (g h₁ h₂ : ℕ) :
    (Matrix (Fin g) (Fin h₁) α × Matrix (Fin g) (Fin h₂) α) ≃
      Matrix (Fin g) (Fin (h₁ + h₂)) α where
  toFun p := Matrix.of fun i k ↦ Sum.elim (p.1 i) (p.2 i) (finSumFinEquiv.symm k)
  invFun M := (M.submatrix id (Fin.castAdd h₂), M.submatrix id (Fin.natAdd h₁))
  left_inv p := Prod.ext
    (Matrix.ext fun i j ↦ by simp)
    (Matrix.ext fun i j ↦ by simp)
  right_inv M := Matrix.ext fun i k ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    rcases s with j₁ | j₂ <;> simp

@[simp] private lemma splitColsEquiv_castAdd {α : Type*} {g h₁ h₂ : ℕ}
    (p : Matrix (Fin g) (Fin h₁) α × Matrix (Fin g) (Fin h₂) α) (i : Fin g) (j : Fin h₁) :
    splitColsEquiv α g h₁ h₂ p i (Fin.castAdd h₂ j) = p.1 i j := by
  simp [splitColsEquiv]

@[simp] private lemma splitColsEquiv_natAdd {α : Type*} {g h₁ h₂ : ℕ}
    (p : Matrix (Fin g) (Fin h₁) α × Matrix (Fin g) (Fin h₂) α) (i : Fin g) (j : Fin h₂) :
    splitColsEquiv α g h₁ h₂ p i (Fin.natAdd h₁ j) = p.2 i j := by
  simp [splitColsEquiv]

private lemma hermitianThetaCharTerm_reindex_fromBlocks_eq (d : ℕ) [NeZero d] {g h₁ h₂ : ℕ}
    (P₁ : Matrix (Fin h₁) (Fin h₁) ℂ) (P₂ : Matrix (Fin h₂) (Fin h₂) ℂ)
    (A₀ B₀ : Matrix (Fin g) (Fin (h₁ + h₂)) (ImagQuadField d))
    (W : Matrix (Fin g) (Fin g) ℂ)
    (N₁ : Matrix (Fin g) (Fin h₁) (𝓞 (ImagQuadField d)))
    (N₂ : Matrix (Fin g) (Fin h₂) (𝓞 (ImagQuadField d))) :
    hermitianThetaCharTerm d ((Matrix.fromBlocks P₁ 0 0 P₂).reindex finSumFinEquiv finSumFinEquiv)
        A₀ B₀ W (splitColsEquiv (𝓞 (ImagQuadField d)) g h₁ h₂ (N₁, N₂)) =
      hermitianThetaCharTerm d P₁ (A₀.submatrix id (Fin.castAdd h₂))
          (B₀.submatrix id (Fin.castAdd h₂)) W N₁ *
        hermitianThetaCharTerm d P₂ (A₀.submatrix id (Fin.natAdd h₁))
          (B₀.submatrix id (Fin.natAdd h₁)) W N₂ := by
  rw [hermitianThetaCharTerm_def, hermitianThetaCharTerm_def, hermitianThetaCharTerm_def]
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  set N := splitColsEquiv (𝓞 (ImagQuadField d)) g h₁ h₂ (N₁, N₂)
  set X : Matrix (Fin g) (Fin (h₁ + h₂)) ℂ :=
    mapImagQuadComplex d (N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + A₀)
  set X₁ : Matrix (Fin g) (Fin h₁) ℂ :=
    mapImagQuadComplex d (N₁.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
      A₀.submatrix id (Fin.castAdd h₂))
  set X₂ : Matrix (Fin g) (Fin h₂) ℂ :=
    mapImagQuadComplex d (N₂.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) +
      A₀.submatrix id (Fin.natAdd h₁))
  set Bℂ : Matrix (Fin g) (Fin (h₁ + h₂)) ℂ := mapImagQuadComplex d B₀
  set B₁ℂ : Matrix (Fin g) (Fin h₁) ℂ := mapImagQuadComplex d (B₀.submatrix id (Fin.castAdd h₂))
  set B₂ℂ : Matrix (Fin g) (Fin h₂) ℂ := mapImagQuadComplex d (B₀.submatrix id (Fin.natAdd h₁))
  have hX₁ : ∀ i j, X i (Fin.castAdd h₂ j) = X₁ i j := fun i j ↦ by simp [X, X₁, N]
  have hX₂ : ∀ i j, X i (Fin.natAdd h₁ j) = X₂ i j := fun i j ↦ by simp [X, X₂, N]
  have hB₁ : ∀ i j, Bℂ i (Fin.castAdd h₂ j) = B₁ℂ i j := fun i j ↦ by simp [Bℂ, B₁ℂ]
  have hB₂ : ∀ i j, Bℂ i (Fin.natAdd h₁ j) = B₂ℂ i j := fun i j ↦ by simp [Bℂ, B₂ℂ]
  have htr1 : Matrix.trace (Xᴴ * W * X *
        ((Matrix.fromBlocks P₁ 0 0 P₂).reindex finSumFinEquiv finSumFinEquiv)) =
      Matrix.trace (X₁ᴴ * W * X₁ * P₁) + Matrix.trace (X₂ᴴ * W * X₂ * P₂) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      have hzero : (∑ k₂ : Fin h₂, (Xᴴ * W * X) (finSumFinEquiv (Sum.inl j₁))
          (finSumFinEquiv (Sum.inr k₂)) *
          ((Matrix.fromBlocks P₁ 0 0 P₂).reindex finSumFinEquiv finSumFinEquiv)
            (finSumFinEquiv (Sum.inr k₂)) (finSumFinEquiv (Sum.inl j₁))) = 0 :=
        Finset.sum_eq_zero fun k₂ _ ↦ by simp
      rw [hzero, add_zero, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      simp [Matrix.mul_apply, hX₁]
    · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      have hzero : (∑ k₁ : Fin h₁, (Xᴴ * W * X) (finSumFinEquiv (Sum.inr j₂))
          (finSumFinEquiv (Sum.inl k₁)) *
          ((Matrix.fromBlocks P₁ 0 0 P₂).reindex finSumFinEquiv finSumFinEquiv)
            (finSumFinEquiv (Sum.inl k₁)) (finSumFinEquiv (Sum.inr j₂))) = 0 :=
        Finset.sum_eq_zero fun k₁ _ ↦ by simp
      rw [hzero, zero_add, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp [Matrix.mul_apply, hX₂]
  have htr2 : Matrix.trace (Xᴴ * Bℂ) = Matrix.trace (X₁ᴴ * B₁ℂ) + Matrix.trace (X₂ᴴ * B₂ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun j₁ _ ↦ by simp [Matrix.mul_apply, hX₁, hB₁]
    · exact Finset.sum_congr rfl fun j₂ _ ↦ by simp [Matrix.mul_apply, hX₂, hB₂]
  rw [htr1, htr2, Complex.add_re, Complex.ofReal_add]
  ring

/-- **Block-diagonal factorization of `hermitianThetaChar`**: for positive-definite matrices
$P_1 \in \mathrm{Mat}(h_1, h_1; \mathbb{C})$ and $P_2 \in \mathrm{Mat}(h_2, h_2; \mathbb{C})$ and
$W \in \mathbb{H}_{\mathrm{I}}^{(g)}$, `hermitianThetaChar` on the block-diagonal sum
$\mathrm{diag}(P_1, P_2)$ factors as the product of `hermitianThetaChar` on $P_1$ and $P_2$. -/
theorem hermitianThetaChar_reindex_fromBlocks (d : ℕ) [NeZero d] {g h₁ h₂ : ℕ}
    {P₁ : Matrix (Fin h₁) (Fin h₁) ℂ} (hP₁ : P₁.PosDef)
    {P₂ : Matrix (Fin h₂) (Fin h₂) ℂ} (hP₂ : P₂.PosDef)
    (A₀ B₀ : Matrix (Fin g) (Fin (h₁ + h₂)) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaChar d ((Matrix.fromBlocks P₁ 0 0 P₂).reindex finSumFinEquiv finSumFinEquiv)
        A₀ B₀ W =
      hermitianThetaChar d P₁ (A₀.submatrix id (Fin.castAdd h₂))
          (B₀.submatrix id (Fin.castAdd h₂)) W *
        hermitianThetaChar d P₂ (A₀.submatrix id (Fin.natAdd h₁))
          (B₀.submatrix id (Fin.natAdd h₁)) W := by
  have hs₁ := summable_norm_hermitianThetaCharTerm d hP₁
    (A₀.submatrix id (Fin.castAdd h₂)) (B₀.submatrix id (Fin.castAdd h₂)) hW
  have hs₂ := summable_norm_hermitianThetaCharTerm d hP₂
    (A₀.submatrix id (Fin.natAdd h₁)) (B₀.submatrix id (Fin.natAdd h₁)) hW
  rw [hermitianThetaChar_def, hermitianThetaChar_def, hermitianThetaChar_def,
    tsum_mul_tsum_of_summable_norm hs₁ hs₂,
    ← (splitColsEquiv (𝓞 (ImagQuadField d)) g h₁ h₂).tsum_eq]
  exact tsum_congr fun p ↦ hermitianThetaCharTerm_reindex_fromBlocks_eq d P₁ P₂ A₀ B₀ W p.1 p.2

/-- **Diagonal product factorization**: for positive real weights $\alpha_1, \ldots, \alpha_h > 0$
and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$$\Theta^{\mathrm{diag}(\alpha_1, \ldots, \alpha_h)}\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W) =
\prod_{j=1}^h \Theta\begin{bmatrix} a_j \\ b_j \end{bmatrix}(\alpha_j W).$$ -/
theorem hermitianThetaChar_diagonal (d : ℕ) [NeZero d] {g h : ℕ}
    {α : Fin h → ℝ} (hα : ∀ j, 0 < α j)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaChar d (Matrix.diagonal fun j ↦ (α j : ℂ)) A₀ B₀ W =
      ∏ j : Fin h, hermitianThetaVec d (fun i ↦ A₀ i j) (fun i ↦ B₀ i j) ((α j : ℂ) • W) := by
  induction h with
  | zero => simp
  | succ h ih =>
    let α₁ : Fin h → ℝ := fun j ↦ α (Fin.castAdd 1 j)
    let α₂ : Fin 1 → ℝ := fun j ↦ α (Fin.natAdd h j)
    have hP₁ : (Matrix.diagonal fun j ↦ (α₁ j : ℂ)).PosDef :=
      Matrix.PosDef.diagonal fun j ↦ RCLike.ofReal_pos.mpr (hα (Fin.castAdd 1 j))
    have hP₂ : (Matrix.diagonal fun j ↦ (α₂ j : ℂ)).PosDef :=
      Matrix.PosDef.diagonal fun j ↦ RCLike.ofReal_pos.mpr (hα (Fin.natAdd h j))
    have hdiag_eq : (Matrix.diagonal fun j : Fin (h + 1) ↦ (α j : ℂ)) =
        (Matrix.fromBlocks (Matrix.diagonal fun j ↦ (α₁ j : ℂ)) 0 0
          (Matrix.diagonal fun j ↦ (α₂ j : ℂ))).reindex finSumFinEquiv finSumFinEquiv := by
      ext r s
      obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
      obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective s
      rcases r' with r₁ | r₂ <;> rcases s' with s₁ | s₂
      · simp [α₁, Matrix.diagonal, Fin.ext_iff]
      · have hne : Fin.castAdd 1 r₁ ≠ Fin.natAdd h s₂ := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        simp [Matrix.diagonal_apply_ne _ hne]
      · have hne : Fin.natAdd h r₂ ≠ Fin.castAdd 1 s₁ := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        simp [Matrix.diagonal_apply_ne _ hne]
      · simp [α₂, Matrix.diagonal, Fin.ext_iff]
    have hdiag_one : (Matrix.diagonal fun j : Fin 1 ↦ (α₂ j : ℂ)) =
        (α (Fin.last h) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [α₂, Fin.natAdd, Fin.last]
    have hlast : Fin.natAdd h (0 : Fin 1) = Fin.last h := by ext; simp
    have hcast : ∀ j : Fin h, Fin.castAdd 1 j = j.castSucc := fun _ ↦ rfl
    rw [hdiag_eq, hermitianThetaChar_reindex_fromBlocks d hP₁ hP₂ A₀ B₀ hW,
      ih (fun j ↦ hα (Fin.castAdd 1 j)), hdiag_one, hermitianThetaChar_fin_one_smul,
      Fin.prod_univ_castSucc]
    simp only [Matrix.submatrix_apply, id_eq, hcast, hlast]

/-- Rational specialization of `hermitianThetaChar_diagonal` for positive rational weights
$\alpha_j \in \mathbb{Q}_{> 0}$. -/
theorem hermitianThetaChar_diagonal_rat (d : ℕ) [NeZero d] {g h : ℕ}
    {α : Fin h → ℚ} (hα : ∀ j, 0 < α j)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaChar d (Matrix.diagonal fun j ↦ (α j : ℂ)) A₀ B₀ W =
      ∏ j : Fin h, hermitianThetaVec d (fun i ↦ A₀ i j) (fun i ↦ B₀ i j) ((α j : ℂ) • W) := by
  have h := hermitianThetaChar_diagonal d (α := fun j ↦ (α j : ℝ))
    (fun j ↦ Rat.cast_pos.mpr (hα j)) A₀ B₀ hW
  simpa only [Complex.ofReal_ratCast] using h

/-- **Identity-matrix product factorization**: for $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$$\Theta^{I_h}\begin{bmatrix} A_0 \\ B_0 \end{bmatrix}(W) =
\prod_{j=1}^h \Theta\begin{bmatrix} a_j \\ b_j \end{bmatrix}(W).$$ -/
theorem hermitianThetaChar_one (d : ℕ) [NeZero d] {g h : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaChar d (1 : Matrix (Fin h) (Fin h) ℂ) A₀ B₀ W =
      ∏ j : Fin h, hermitianThetaVec d (fun i ↦ A₀ i j) (fun i ↦ B₀ i j) W := by
  have hone : (1 : Matrix (Fin h) (Fin h) ℂ) = Matrix.diagonal fun _ ↦ ((1 : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hone, hermitianThetaChar_diagonal d (fun _ ↦ zero_lt_one) A₀ B₀ hW]
  simp

end Factorizations

/-! ### 5. Basepoint Real-Positivity and Strict Radial Monotonicity -/

section BasepointPositivity

/-- Along $W = t i I_g$ ($t \in \mathbb{R}$) and $b = 0$, every summand of `hermitianThetaVecTerm`
is the coerced positive real Gaussian
$\exp\bigl(-\pi t \sum_i \|(n_i + a_i)_{\mathbb{C}}\|^2\bigr)$. -/
theorem hermitianThetaVecTerm_zero_ofReal_smul_I_smul_one (d : ℕ) [NeZero d] {g : ℕ}
    (a : Fin g → ImagQuadField d) (t : ℝ) (n : Fin g → 𝓞 (ImagQuadField d)) :
    hermitianThetaVecTerm d a 0
        (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) n =
      ↑(Real.exp (-Real.pi * t *
        ∑ i : Fin g, ‖imagQuadToComplex d ((n i : ImagQuadField d) + a i)‖ ^ 2)) := by
  set S : ℝ := ∑ i : Fin g, ‖imagQuadToComplex d ((n i : ImagQuadField d) + a i)‖ ^ 2
  rw [hermitianThetaVecTerm_def, Complex.ofReal_exp]
  dsimp only
  congr 1
  set x : Fin g → ℂ := fun i ↦ imagQuadToComplex d ((n i : ImagQuadField d) + a i)
  have hmul : (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) *ᵥ x =
      ((t : ℂ) * Complex.I) • x := by
    rw [smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdot : star x ⬝ᵥ x = (S : ℂ) := by
    simp only [S, x, dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb0 : (fun i : Fin g ↦ imagQuadToComplex d ((0 : Fin g → ImagQuadField d) i)) = 0 :=
    funext fun _ ↦ by simp
  rw [hmul, hb0, dotProduct_zero, Complex.zero_re, Complex.ofReal_zero, mul_zero, add_zero,
    dotProduct_smul, smul_eq_mul, hdot, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination (↑Real.pi * (t : ℂ) * (S : ℂ)) * Complex.I_sq

private lemma summable_real_gaussian_vec (d : ℕ) [NeZero d] {g : ℕ}
    (a : Fin g → ImagQuadField d) {t : ℝ} (ht : 0 < t) :
    Summable fun n : Fin g → 𝓞 (ImagQuadField d) ↦
      Real.exp (-Real.pi * t *
        ∑ i : Fin g, ‖imagQuadToComplex d ((n i : ImagQuadField d) + a i)‖ ^ 2) := by
  have hW :
      ((((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)))).IsHermitianUpperHalf :=
    Matrix.IsHermitianUpperHalf.I_smul_one.pos_real_smul ht
  have hsum := summable_norm_hermitianThetaVecTerm d a 0 hW
  refine hsum.congr fun n ↦ ?_
  rw [hermitianThetaVecTerm_zero_ofReal_smul_I_smul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_eq_tsum (d : ℕ) [NeZero d] {g : ℕ}
    (a : Fin g → ImagQuadField d) {t : ℝ} (ht : 0 < t) :
    (hermitianThetaVec d a 0
        (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)))).re =
      ∑' n : Fin g → 𝓞 (ImagQuadField d),
        Real.exp (-Real.pi * t *
          ∑ i : Fin g, ‖imagQuadToComplex d ((n i : ImagQuadField d) + a i)‖ ^ 2) := by
  have hsum := summable_hermitianThetaVecTerm d a 0
    (Matrix.IsHermitianUpperHalf.I_smul_one.pos_real_smul ht)
  rw [hermitianThetaVec_def]
  change Complex.reCLM (∑' n, hermitianThetaVecTerm d a 0
    (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) n) = _
  rw [Complex.reCLM.map_tsum hsum]
  refine tsum_congr fun n ↦ ?_
  change (hermitianThetaVecTerm d a 0
    (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) n).re = _
  rw [hermitianThetaVecTerm_zero_ofReal_smul_I_smul_one, Complex.ofReal_re]

/-- At $W = t i I_g$ ($t > 0$) and $b = 0$, $\Theta\begin{bmatrix} a \\ 0 \end{bmatrix}(t i I_g)$
has zero imaginary part. -/
theorem im_hermitianThetaVec_zero_ofReal_smul_I_smul_one (d : ℕ) [NeZero d] {g : ℕ}
    (a : Fin g → ImagQuadField d) {t : ℝ} (ht : 0 < t) :
    (hermitianThetaVec d a 0
      (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)))).im = 0 := by
  have hsum := summable_hermitianThetaVecTerm d a 0
    (Matrix.IsHermitianUpperHalf.I_smul_one.pos_real_smul ht)
  rw [hermitianThetaVec_def]
  change Complex.imCLM (∑' n, hermitianThetaVecTerm d a 0
    (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) n) = 0
  rw [Complex.imCLM.map_tsum hsum]
  convert tsum_zero with n
  change (hermitianThetaVecTerm d a 0
    (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) n).im = 0
  rw [hermitianThetaVecTerm_zero_ofReal_smul_I_smul_one, Complex.ofReal_im]

/-- At $W = t i I_g$ ($t > 0$) and $b = 0$, $\Theta\begin{bmatrix} a \\ 0 \end{bmatrix}(t i I_g)$
has strictly positive real part. -/
theorem re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_pos (d : ℕ) [NeZero d] {g : ℕ}
    (a : Fin g → ImagQuadField d) {t : ℝ} (ht : 0 < t) :
    0 < (hermitianThetaVec d a 0
      (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)))).re := by
  rw [re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_eq_tsum d a ht]
  exact (summable_real_gaussian_vec d a ht).tsum_pos
    (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- At $W = t i I_g$ ($t > 0$) and $b = 0$, $\Theta\begin{bmatrix} a \\ 0 \end{bmatrix}(t i I_g)$
is nonzero. -/
theorem hermitianThetaVec_zero_ofReal_smul_I_smul_one_ne_zero (d : ℕ) [NeZero d] {g : ℕ}
    (a : Fin g → ImagQuadField d) {t : ℝ} (ht : 0 < t) :
    hermitianThetaVec d a 0
      (((t : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) ≠ 0 := by
  intro h0
  have hpos := re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_pos d a ht
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Strict radial decrease at $a = b = 0$ for $g \ge 1$**: for $0 < t_1 < t_2$,
$\mathrm{Re}\,\Theta\begin{bmatrix} 0 \\ 0 \end{bmatrix}(t_2 i I_g) <
\mathrm{Re}\,\Theta\begin{bmatrix} 0 \\ 0 \end{bmatrix}(t_1 i I_g)$. -/
theorem re_hermitianThetaVec_zero_zero_ofReal_smul_I_smul_one_strictAnti (d : ℕ) [NeZero d]
    {g : ℕ} (hg : 1 ≤ g) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (htt : t₁ < t₂) :
    (hermitianThetaVec d (g := g) 0 0
      (((t₂ : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)))).re <
    (hermitianThetaVec d (g := g) 0 0
      (((t₁ : ℝ) : ℂ) • (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)))).re := by
  have ht₂ : 0 < t₂ := ht₁.trans htt
  rw [re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_eq_tsum d 0 ht₂,
    re_hermitianThetaVec_zero_ofReal_smul_I_smul_one_eq_tsum d 0 ht₁]
  let n₀ : Fin g → 𝓞 (ImagQuadField d) := fun _ ↦ 1
  refine Summable.tsum_lt_tsum (i := n₀) ?_ ?_
    (summable_real_gaussian_vec d 0 ht₂) (summable_real_gaussian_vec d 0 ht₁)
  · intro n
    simp only [Pi.zero_apply, add_zero]
    refine Real.exp_le_exp.mpr ?_
    set S : ℝ := ∑ i : Fin g, ‖imagQuadToComplex d (n i : ImagQuadField d)‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hπS : 0 ≤ Real.pi * S := mul_nonneg Real.pi_pos.le hS
    have hmul := mul_le_mul_of_nonneg_left htt.le hπS
    linarith
  · simp only [Pi.zero_apply, add_zero]
    refine Real.exp_lt_exp.mpr ?_
    set S₀ : ℝ := ∑ i : Fin g, ‖imagQuadToComplex d (n₀ i : ImagQuadField d)‖ ^ 2
    have hS₀ : 0 < S₀ := by
      have hi₀ : (⟨0, hg⟩ : Fin g) ∈ (Finset.univ : Finset (Fin g)) := Finset.mem_univ _
      refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨0, hg⟩, hi₀, ?_⟩
      simp [n₀]
    have hπS₀ : 0 < Real.pi * S₀ := mul_pos Real.pi_pos hS₀
    have hmul := mul_lt_mul_of_pos_left htt hπS₀
    linarith

end BasepointPositivity

section CongruenceHelpers

/-- Matrix-characteristic periodicity in difference form: if $A_1 - A_2 \in \mathrm{Mat}(g, h;
\mathfrak{O}_K)$, then `hermitianThetaChar d P A₁ B₀ W = hermitianThetaChar d P A₂ B₀ W`. -/
theorem hermitianThetaChar_congr_intMat (d : ℕ) [NeZero d] {g h : ℕ}
    (P : Matrix (Fin h) (Fin h) ℂ) {A₁ A₂ : Matrix (Fin g) (Fin h) (ImagQuadField d)}
    (B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (hA : A₁ - A₂ ∈ intMatAddSubgroup d g h) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d P A₁ B₀ W = hermitianThetaChar d P A₂ B₀ W := by
  simpa only [add_sub_cancel] using hermitianThetaChar_add_intMat d P A₂ B₀ hA W

/-- Vector-characteristic periodicity in difference form: if $a_1 - a_2 \in \mathfrak{O}_K^g$
entrywise, then `hermitianThetaVec d a₁ b W = hermitianThetaVec d a₂ b W`. -/
theorem hermitianThetaVec_congr_int (d : ℕ) [NeZero d] {g : ℕ}
    {a₁ a₂ : Fin g → ImagQuadField d} (b : Fin g → ImagQuadField d)
    (ha : ∀ i, IsIntegral ℤ (a₁ i - a₂ i)) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaVec d a₁ b W = hermitianThetaVec d a₂ b W := by
  let ν : Fin g → 𝓞 (ImagQuadField d) := fun i ↦ ⟨a₁ i - a₂ i, ha i⟩
  have hν : a₂ + (fun i ↦ (ν i : ImagQuadField d)) = a₁ := funext fun i ↦ add_sub_cancel _ _
  rw [← hν, hermitianThetaVec_add_int]

end CongruenceHelpers

end Papers.arxiv_2301_09243

end
