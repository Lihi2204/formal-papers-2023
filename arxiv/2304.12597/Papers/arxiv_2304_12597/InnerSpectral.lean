module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Davide Palitta, "A New
   ParaDiag Time-Parallel Time Integration Method", arXiv:2304.12597,
   https://arxiv.org/abs/2304.12597, DOI: https://doi.org/10.1137/23m1568028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12597.FourierDFT
public import Papers.arxiv_2304_12597.ParaDiagSMW
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.Dirichlet2DSpectral

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Spectral Conditioning of the ParaDiag Inner Capacitance Matrix and 2D Heat Equation

Formalization of Theorem `th:alg_galerkin` (`eq:ThAlg`), its unitary spectral diagonalization and
exact extremal eigenvalue formulas (Section 6.1), and the 2D Dirichlet heat-equation application
(`eq:heat_eq.Ex1`) from Gander and Palitta (`arXiv:2304.12597`):

1. **Block invertibility for SPD `K`**: strict real-part quadratic-form positivity
   (`shiftedBlock_re_quadratic_pos`), invertibility of every shifted block
   `shiftedBlock K τ ℓ i` (`isUnit_shiftedBlock_of_posDef`), and invertibility of `paradiagBlockP`.
2. **Unitary diagonalization and reality of `J_ℓ`**: diagonalization of `innerOperator K τ ℓ` by
   `U_ℂ = U.map Complex.ofReal` (`innerOperator_eq_unitary_conj_diagonal`) with eigenvalues
   `1 + 1 / ((1 + τ * λ_k) ^ ℓ - 1)` via `one_add_sum_paradiagGamma_div`, zero imaginary part
   (`innerOperator_im_eq_zero`), real SPD matrix `innerOperatorReal`, and Hermitian/real SPD
   (`innerOperator_posDef`, `innerOperatorReal_posDef`).
3. **Exact spectrum, Theorem `th:alg_galerkin`, and Section 6.1 formulas**: exact spectrum
   (`spectrum_innerOperator_eq_range`), extremal eigenvalues (`isLeast_spectrum_innerOperator`,
   `isGreatest_spectrum_innerOperator`, and Section 6.1 sum identities), and condition number bounds
   `innerOperator_l2CondNumber_le` and `innerOperatorReal_spectralCond_le`.
4. **Section 6.1 2D Heat Equation (`eq:heat_eq.Ex1`)**: 2D Dirichlet stiffness matrix `heat2DK`,
   its `Fin (n * n)` indexing `heat2DKFin`, SPD (`heat2DK_posDef`, `heat2DKFin_posDef`), exact
   minimal eigenvalue `heat2DK_minEigenvalue`, condition number bound
   `heat2D_innerOperator_l2CondNumber_le`, and a concrete `n = 1, ℓ = 2, τ = 1` witness.

## Main declarations

- `shiftedBlock_re_quadratic_pos`, `isUnit_shiftedBlock_of_posDef`,
  `isUnit_paradiagBlockP_of_posDef`
- `innerOperator_eq_unitary_conj_diagonal`, `innerOperatorReal`, `innerOperator_im_eq_zero`,
  `innerOperator_eq_map_ofReal`, `innerOperator_posDef`, `innerOperatorReal_posDef`
- `spectrum_innerOperator_eq_range`, `isLeast_spectrum_innerOperator`,
  `isGreatest_spectrum_innerOperator`, `minEigenvalue_innerOperatorReal_eq`,
  `maxEigenvalue_innerOperatorReal_eq`
- `innerOperator_l2CondNumber_le`, `innerOperatorReal_spectralCond_le`
- `heat2DK`, `heat2DKFin`, `heat2DK_posDef`, `heat2DK_minEigenvalue`,
  `heat2D_innerOperator_l2CondNumber_le`

## Source correspondence

`paper_revisionI.tex`, Section 3 (`\label{th:alg_galerkin}`,
`\label{eq:ThAlg}`), Appendix (proof of Theorem `th:alg_galerkin`), and Section 6.1
(`\label{eq:heat_eq.Ex1}` and exact extremal eigenvalue formulas at lines 1110–1112).
-/

public section

namespace Papers.arxiv_2304_12597

open scoped BigOperators Matrix ComplexOrder

/-! ### 1. Quadratic-Form Positivity and Invertibility of Shifted Blocks -/

private lemma posDef_map_ofReal {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    (K.map Complex.ofReal).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hK.isHermitian.map_ofReal fun z hz ↦ ?_
  have him : (star z ⬝ᵥ (K.map Complex.ofReal *ᵥ z)).im = 0 := by
    have hsum : (star z ⬝ᵥ (K.map Complex.ofReal *ᵥ z)).im =
        ∑ a : Fin n, ∑ b : Fin n,
          K a b * ((z a).re * (z b).im - (z a).im * (z b).re) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
        Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hswap : (∑ a : Fin n, ∑ b : Fin n,
          K a b * ((z a).re * (z b).im - (z a).im * (z b).re)) =
        -(∑ a : Fin n, ∑ b : Fin n,
          K a b * ((z a).re * (z b).im - (z a).im * (z b).re)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsym : K a b = K b a := hK.isHermitian.isSymm.apply b a
      rw [hsym]
      ring
    linarith
  let x : Fin n → ℝ := fun a ↦ (z a).re
  let y : Fin n → ℝ := fun a ↦ (z a).im
  have hre : (star z ⬝ᵥ (K.map Complex.ofReal *ᵥ z)).re = x ⬝ᵥ (K *ᵥ x) + y ⬝ᵥ (K *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
      Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [x, y, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h0
    rw [not_or, not_ne_iff, not_ne_iff] at h0
    apply hz
    ext a
    exact Complex.ext (congrFun h0.1 a) (congrFun h0.2 a)
  have hx_nonneg : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by
    simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nonneg : 0 ≤ y ⬝ᵥ (K *ᵥ y) := by
    simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg y
  have hre_pos : 0 < (star z ⬝ᵥ (K.map Complex.ofReal *ᵥ z)).re := by
    rw [hre]
    rcases hxy with hx | hy
    · have hpos : 0 < x ⬝ᵥ (K *ᵥ x) := by
        simpa only [star_trivial] using hK.dotProduct_mulVec_pos hx
      linarith
    · have hpos : 0 < y ⬝ᵥ (K *ᵥ y) := by
        simpa only [star_trivial] using hK.dotProduct_mulVec_pos hy
      linarith
  exact Complex.pos_iff.mpr ⟨hre_pos, him.symm⟩

/-- Strict real-part positivity of the quadratic form for `((1 - w) I + τ K)` whenever `K` is
SPD, `τ > 0`, and `‖w‖ ≤ 1`. -/
theorem shiftedBlock_re_quadratic_pos {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : ‖w‖ ≤ 1) {z : Fin n → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ
      (((1 - w) • (1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal) *ᵥ z)).re := by
  have hKC := posDef_map_ofReal hK
  have hsplit :
      (star z ⬝ᵥ
          (((1 - w) • (1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal) *ᵥ z)).re =
        ((1 - w) * (star z ⬝ᵥ z)).re +
          ((τ : ℂ) * (star z ⬝ᵥ (K.map Complex.ofReal *ᵥ z))).re := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re]
  have hzz : star z ⬝ᵥ z = ((∑ a : Fin n, ‖z a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum]
    push_cast
    rfl
  have hnorm_nonneg : 0 ≤ ∑ a : Fin n, ‖z a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ sq_nonneg ‖z a‖
  have hw_le : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have hterm1 : 0 ≤ ((1 - w) * (star z ⬝ᵥ z)).re := by
    rw [hzz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.one_re]
    exact mul_nonneg (sub_nonneg.mpr hw_le) hnorm_nonneg
  have hKpos : 0 < (star z ⬝ᵥ (K.map Complex.ofReal *ᵥ z)).re :=
    (Complex.pos_iff.mp (hKC.dotProduct_mulVec_pos hz)).1
  have hterm2 : 0 < ((τ : ℂ) * (star z ⬝ᵥ (K.map Complex.ofReal *ᵥ z))).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hτ hKpos
  linarith

/-- Every complex shifted block `(1 - π_i) I_n + τ K` is invertible (`IsUnit`) when `K` is SPD
and `τ > 0`. -/
theorem isUnit_shiftedBlock_of_posDef {n ℓ : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin ℓ) : IsUnit (shiftedBlock K τ ℓ i) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  by_contra hne
  have hz : u - v ≠ 0 := sub_ne_zero.mpr hne
  have h0 : shiftedBlock K τ ℓ i *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hpos := shiftedBlock_re_quadratic_pos hK hτ (norm_paradiagEig ℓ i).le hz
  rw [← shiftedBlock_def, h0, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- The block-diagonal Kronecker operator `paradiagBlockP K τ ℓ` is invertible when `K` is SPD
and `τ > 0`. -/
theorem isUnit_paradiagBlockP_of_posDef {n ℓ : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef)
    {τ : ℝ} (hτ : 0 < τ) : IsUnit (paradiagBlockP K τ ℓ) :=
  (isUnit_paradiagBlockP_iff K τ ℓ).mpr (isUnit_shiftedBlock_of_posDef hK hτ)

/-! ### 2. Unitary Diagonalization, Reality, and Positive Definiteness of `J_ℓ` -/

private lemma map_ofReal_mul {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_ofReal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma map_ofReal_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun k ↦ (d k : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma conjTranspose_map_ofReal {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᴴ.map Complex.ofReal := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.map_apply]

private lemma eigenvectorUnitary_map_ofReal_mul_conjTranspose {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    let U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
      (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    U_ℂ * U_ℂᴴ = 1 := by
  dsimp only
  let U : Matrix (Fin n) (Fin n) ℝ := hK.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hK.eigenvectorUnitary
  rw [conjTranspose_map_ofReal, ← map_ofReal_mul, hU, map_ofReal_one]

private lemma eigenvectorUnitary_map_ofReal_conjTranspose_mul {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    let U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
      (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    U_ℂᴴ * U_ℂ = 1 := by
  dsimp only
  let U : Matrix (Fin n) (Fin n) ℝ := hK.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hK.eigenvectorUnitary
  rw [conjTranspose_map_ofReal, ← map_ofReal_mul, hU, map_ofReal_one]

private lemma map_ofReal_eq_eigenvectorUnitary_conj_diagonal {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    let U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
      (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    K.map Complex.ofReal =
      U_ℂ * Matrix.diagonal (fun k : Fin n ↦ (hK.eigenvalues k : ℂ)) * U_ℂᴴ := by
  dsimp only
  let U : Matrix (Fin n) (Fin n) ℝ := hK.eigenvectorUnitary
  have hspec : K = U * Matrix.diagonal hK.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hK.spectral_theorem
  calc K.map Complex.ofReal
      = (U * Matrix.diagonal hK.eigenvalues * Uᴴ).map Complex.ofReal :=
        congrArg (Matrix.map · Complex.ofReal) hspec
    _ = U.map Complex.ofReal * Matrix.diagonal (fun k ↦ (hK.eigenvalues k : ℂ)) *
          (U.map Complex.ofReal)ᴴ := by
        rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_diagonal, conjTranspose_map_ofReal]

private lemma shiftedBlock_inv_eq_unitary_conj_diagonal {n ℓ : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) (i : Fin ℓ) :
    let U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
      (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    (shiftedBlock K τ ℓ i)⁻¹ =
      U_ℂ * Matrix.diagonal (fun k : Fin n ↦
        ((1 : ℂ) - paradiagEig ℓ i + (τ : ℂ) * (hK.isHermitian.eigenvalues k : ℂ))⁻¹) * U_ℂᴴ := by
  dsimp only
  set U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
    (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
  set d : Fin n → ℂ :=
    fun k ↦ (1 : ℂ) - paradiagEig ℓ i + (τ : ℂ) * (hK.isHermitian.eigenvalues k : ℂ)
  have hUU : U_ℂ * U_ℂᴴ = 1 := eigenvectorUnitary_map_ofReal_mul_conjTranspose hK.isHermitian
  have hUHU : U_ℂᴴ * U_ℂ = 1 := eigenvectorUnitary_map_ofReal_conjTranspose_mul hK.isHermitian
  have hB : shiftedBlock K τ ℓ i = U_ℂ * Matrix.diagonal d * U_ℂᴴ := by
    rw [shiftedBlock_def, map_ofReal_eq_eigenvectorUnitary_conj_diagonal hK.isHermitian]
    have h1 : (1 - paradiagEig ℓ i) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        U_ℂ * Matrix.diagonal (fun _ : Fin n ↦ 1 - paradiagEig ℓ i) * U_ℂᴴ := by
      have hdiag : Matrix.diagonal (fun _ : Fin n ↦ 1 - paradiagEig ℓ i) =
          (1 - paradiagEig ℓ i) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hKsmul : (τ : ℂ) • (U_ℂ * Matrix.diagonal (fun k ↦ (hK.isHermitian.eigenvalues k : ℂ)) *
        U_ℂᴴ) = U_ℂ * Matrix.diagonal (fun k ↦ (τ : ℂ) * (hK.isHermitian.eigenvalues k : ℂ)) *
        U_ℂᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [h1, hKsmul, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hd_ne (k : Fin n) : d k ≠ 0 := by
    have hτlam : 0 < τ * hK.isHermitian.eigenvalues k := mul_pos hτ (hK.eigenvalues_pos k)
    have hpi : (paradiagEig ℓ i).re ≤ 1 :=
      (Complex.re_le_norm (paradiagEig ℓ i)).trans_eq (norm_paradiagEig ℓ i)
    have hre : 0 < (d k).re := by
      simp only [d, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    exact fun h0 ↦ hre.ne' (by rw [h0, Complex.zero_re])
  refine Matrix.inv_eq_right_inv ?_
  rw [hB]
  calc (U_ℂ * Matrix.diagonal d * U_ℂᴴ) * (U_ℂ * Matrix.diagonal (fun k ↦ (d k)⁻¹) * U_ℂᴴ)
      = U_ℂ * Matrix.diagonal d * (U_ℂᴴ * U_ℂ) * Matrix.diagonal (fun k ↦ (d k)⁻¹) * U_ℂᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U_ℂ * (Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * U_ℂᴴ := by
        rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U_ℂ * U_ℂᴴ := by
        have hdmul : Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext a b; by_cases hab : a = b
          · subst hab; simp [mul_inv_cancel₀ (hd_ne a)]
          · simp [hab]
        rw [hdmul, Matrix.mul_one]
    _ = 1 := hUU

/-- Unitary spectral diagonalization of `innerOperator K τ ℓ` by
`U_ℂ = (hK.isHermitian.eigenvectorUnitary).map Complex.ofReal` with eigenvalues
`1 + 1 / ((1 + τ * λ_k) ^ ℓ - 1)`. -/
theorem innerOperator_eq_unitary_conj_diagonal {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    let U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
      (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    innerOperator K τ ℓ =
      U_ℂ * Matrix.diagonal (fun k : Fin n ↦
        ((1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1) : ℝ) : ℂ)) * U_ℂᴴ := by
  dsimp only
  set U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
    (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
  have hUU : U_ℂ * U_ℂᴴ = 1 := eigenvectorUnitary_map_ofReal_mul_conjTranspose hK.isHermitian
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = U_ℂ * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℂ)) *
      U_ℂᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
  have hterm (i : Fin ℓ) : paradiagGamma ℓ i • (shiftedBlock K τ ℓ i)⁻¹ =
      U_ℂ * Matrix.diagonal (fun k : Fin n ↦
        paradiagGamma ℓ i /
          ((1 : ℂ) - paradiagEig ℓ i + (τ : ℂ) * (hK.isHermitian.eigenvalues k : ℂ))) *
        U_ℂᴴ := by
    rw [shiftedBlock_inv_eq_unitary_conj_diagonal hK hτ i, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b; by_cases hab : a = b
    · subst hab; simp [div_eq_mul_inv]
    · simp [hab]
  rw [innerOperator_def, h1]
  simp_rw [hterm]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply_eq]
    have hx := one_add_sum_paradiagGamma_div (ℓ := ℓ) (mul_pos hτ (hK.eigenvalues_pos a))
    simpa [Complex.ofReal_mul] using hx
  · simp [Matrix.sum_apply, hab]

/-- Real part of `innerOperator K τ ℓ`, matching the real symmetric inner operator `J_ℓ`. -/
noncomputable def innerOperatorReal {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (innerOperator K τ ℓ).map Complex.re

theorem innerOperatorReal_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) :
    innerOperatorReal K τ ℓ = (innerOperator K τ ℓ).map Complex.re := by rfl

@[simp, grind =]
theorem innerOperatorReal_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (a b : Fin n) : innerOperatorReal K τ ℓ a b = (innerOperator K τ ℓ a b).re := by rfl

private lemma innerOperatorReal_eq_orthogonal_conj_diagonal {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    let U : Matrix (Fin n) (Fin n) ℝ := hK.isHermitian.eigenvectorUnitary
    innerOperatorReal K τ ℓ =
      U * Matrix.diagonal (fun k : Fin n ↦
        1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1)) * Uᴴ := by
  dsimp only
  set U : Matrix (Fin n) (Fin n) ℝ :=
    (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ : Fin n → ℝ := fun k ↦ 1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1)
  have hC : innerOperator K τ ℓ = (U * Matrix.diagonal μ * Uᴴ).map Complex.ofReal := by
    rw [innerOperator_eq_unitary_conj_diagonal hK hτ, map_ofReal_mul, map_ofReal_mul,
      map_ofReal_diagonal, conjTranspose_map_ofReal]
  ext a b
  rw [innerOperatorReal_apply, hC, Matrix.map_apply, Complex.ofReal_re]

/-- Every entry of `innerOperator K τ ℓ` has zero imaginary part when `K` is SPD, `τ > 0`, and
`ℓ ≥ 1`. -/
theorem innerOperator_im_eq_zero {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) (a b : Fin n) :
    (innerOperator K τ ℓ a b).im = 0 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hK.isHermitian.eigenvectorUnitary
  let μ : Fin n → ℝ := fun k ↦ 1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1)
  have hC : innerOperator K τ ℓ = (U * Matrix.diagonal μ * Uᴴ).map Complex.ofReal := by
    rw [innerOperator_eq_unitary_conj_diagonal hK hτ, map_ofReal_mul, map_ofReal_mul,
      map_ofReal_diagonal, conjTranspose_map_ofReal]
  rw [hC, Matrix.map_apply, Complex.ofReal_im]

/-- `innerOperator K τ ℓ` is the complexification of `innerOperatorReal K τ ℓ`. -/
theorem innerOperator_eq_map_ofReal {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    innerOperator K τ ℓ = (innerOperatorReal K τ ℓ).map Complex.ofReal := by
  ext a b
  rw [Matrix.map_apply, innerOperatorReal_apply]
  exact Complex.ext rfl (innerOperator_im_eq_zero hK hτ a b)

/-- `innerOperator K τ ℓ` is Hermitian positive definite for all `ℓ ≥ 1`, `τ > 0`, and `K` SPD
(Theorem `th:alg_galerkin`, part 1). -/
theorem innerOperator_posDef {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (innerOperator K τ ℓ).PosDef := by
  rw [innerOperator_eq_unitary_conj_diagonal hK hτ]
  set U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
    (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
  have hU_unit : IsUnit U_ℂ :=
    ⟨⟨U_ℂ, U_ℂᴴ, eigenvectorUnitary_map_ofReal_mul_conjTranspose hK.isHermitian,
      eigenvectorUnitary_map_ofReal_conjTranspose_mul hK.isHermitian⟩, rfl⟩
  have hdiag : (Matrix.diagonal (fun k : Fin n ↦
      ((1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1) : ℝ) : ℂ))).PosDef := by
    refine Matrix.PosDef.diagonal fun k ↦ Complex.pos_iff.mpr ⟨?_, rfl⟩
    have hpos := one_div_pow_succ_sub_one_pos (ℓ := ℓ) (mul_pos hτ (hK.eigenvalues_pos k))
    simp only [Complex.ofReal_re]
    linarith
  exact hdiag.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hU_unit)

/-- `innerOperatorReal K τ ℓ` is real symmetric positive definite for all `ℓ ≥ 1`, `τ > 0`, and
`K` SPD. -/
theorem innerOperatorReal_posDef {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (innerOperatorReal K τ ℓ).PosDef :=
  (innerOperator_posDef (ℓ := ℓ) hK hτ).map_re

/-! ### 3. Exact Spectrum, Extremal Eigenvalues, and Theorem `th:alg_galerkin` -/

/-- Exact real spectrum of `innerOperator K τ ℓ` when `K` is SPD, `τ > 0`, and `ℓ ≥ 1`. -/
theorem spectrum_innerOperator_eq_range {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    spectrum ℝ (innerOperator K τ ℓ) =
      Set.range (fun k : Fin n ↦ 1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1)) := by
  set U_ℂ : Matrix (Fin n) (Fin n) ℂ :=
    (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
  set μ : Fin n → ℝ := fun k ↦ 1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1)
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨U_ℂ, U_ℂᴴ, eigenvectorUnitary_map_ofReal_mul_conjTranspose hK.isHermitian,
      eigenvectorUnitary_map_ofReal_conjTranspose_mul hK.isHermitian⟩
  have hconj : innerOperator K τ ℓ =
      (u : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun k ↦ (μ k : ℂ)) *
        ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) :=
    innerOperator_eq_unitary_conj_diagonal hK hτ
  rw [hconj, spectrum.units_conjugate]
  ext x
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
  change (x : ℂ) ∈ Set.range (fun k ↦ (μ k : ℂ)) ↔ x ∈ Set.range μ
  simp only [Set.mem_range, Complex.ofReal_inj]

/-- Exact real spectrum of `innerOperatorReal K τ ℓ` when `K` is SPD, `τ > 0`, and `ℓ ≥ 1`. -/
theorem spectrum_innerOperatorReal_eq_range {n ℓ : ℕ} [NeZero ℓ]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    spectrum ℝ (innerOperatorReal K τ ℓ) =
      Set.range (fun k : Fin n ↦ 1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1)) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ : Fin n → ℝ := fun k ↦ 1 + 1 / ((1 + τ * hK.isHermitian.eigenvalues k) ^ ℓ - 1)
  have hU_mul : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hK.isHermitian.eigenvectorUnitary
  have hH_mul : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hK.isHermitian.eigenvectorUnitary
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨U, Uᴴ, hU_mul, hH_mul⟩
  have hconj : innerOperatorReal K τ ℓ =
      (u : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal μ *
        ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) :=
    innerOperatorReal_eq_orthogonal_conj_diagonal hK hτ
  rw [hconj, spectrum.units_conjugate, spectrum_diagonal]

private lemma mem_spectrum_of_mulVec_eq_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {μ : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) : μ ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff]
  intro hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
  have h0 : (algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ - A) *ᵥ v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      heig, sub_self]
  exact hv (hinj (h0.trans (Matrix.mulVec_zero _).symm))

private lemma exists_eigenvalue_eq_minEigenvalue {n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    ∃ k : Fin n, hK.isHermitian.eigenvalues k = hK.isHermitian.isSymm.minEigenvalue := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  obtain ⟨v, hv1, heig⟩ := hK.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hmem : hK.isHermitian.isSymm.minEigenvalue ∈ spectrum ℝ K :=
    mem_spectrum_of_mulVec_eq_smul K hv_ne heig
  rw [hK.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  exact hmem

private lemma exists_eigenvalue_eq_maxEigenvalue {n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    ∃ k : Fin n, hK.isHermitian.eigenvalues k = hK.isHermitian.isSymm.maxEigenvalue := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  obtain ⟨v, hv1, heig⟩ := hK.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hmem : hK.isHermitian.isSymm.maxEigenvalue ∈ spectrum ℝ K :=
    mem_spectrum_of_mulVec_eq_smul K hv_ne heig
  rw [hK.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  exact hmem

private lemma eigenvalues_mem_Icc_min_max {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (k : Fin n) :
    hK.isHermitian.eigenvalues k ∈
      Set.Icc hK.isHermitian.isSymm.minEigenvalue hK.isHermitian.isSymm.maxEigenvalue := by
  have hv_ne : (⇑(hK.isHermitian.eigenvectorBasis k) : Fin n → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hK.isHermitian.eigenvectorBasis.orthonormal.ne_zero k)
  exact hK.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
    (hK.isHermitian.mulVec_eigenvectorBasis k)

private lemma isSymm_minEigenvalue_eq_of_isLeast {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) {μ : ℝ} (hμ : IsLeast (spectrum ℝ A) μ) :
    hA.minEigenvalue = μ := by
  have : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hle : μ ≤ hA.minEigenvalue := hμ.2 (mem_spectrum_of_mulVec_eq_smul A hv_ne heig)
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hmem := hμ.1
  rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hvi_ne : (⇑(hH.eigenvectorBasis i) : Fin m → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have hge := (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hvi_ne (hi ▸ hH.mulVec_eigenvectorBasis i)).1
  exact le_antisymm hge hle

private lemma isSymm_maxEigenvalue_eq_of_isGreatest {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) {L : ℝ} (hL : IsGreatest (spectrum ℝ A) L) :
    hA.maxEigenvalue = L := by
  have : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hge : hA.maxEigenvalue ≤ L := hL.2 (mem_spectrum_of_mulVec_eq_smul A hv_ne heig)
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hmem := hL.1
  rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hvi_ne : (⇑(hH.eigenvectorBasis i) : Fin m → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have hle := (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hvi_ne (hi ▸ hH.mulVec_eigenvectorBasis i)).2
  exact le_antisymm hge hle

/-- Exact minimum eigenvalue of `innerOperator K τ ℓ` (Section 6.1, line 1111):
`λ_min(J_ℓ) = 1 + 1 / ((1 + τ λ_max(K)) ^ ℓ - 1)`. -/
theorem isLeast_spectrum_innerOperator {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    IsLeast (spectrum ℝ (innerOperator K τ ℓ))
      (1 + 1 / ((1 + τ * hK.isHermitian.isSymm.maxEigenvalue) ^ ℓ - 1)) := by
  rw [spectrum_innerOperator_eq_range hK hτ]
  obtain ⟨k_max, hk_max⟩ := exists_eigenvalue_eq_maxEigenvalue hK
  refine ⟨⟨k_max, by dsimp only; rw [hk_max]⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hle : τ * hK.isHermitian.eigenvalues k ≤ τ * hK.isHermitian.isSymm.maxEigenvalue :=
    mul_le_mul_of_nonneg_left (eigenvalues_mem_Icc_min_max hK k).2 hτ.le
  have hanti := one_div_pow_succ_sub_one_anti (ℓ := ℓ) (mul_pos hτ (hK.eigenvalues_pos k)) hle
  linarith

/-- Exact maximum eigenvalue of `innerOperator K τ ℓ` (Section 6.1, line 1111):
`λ_max(J_ℓ) = 1 + 1 / ((1 + τ λ_min(K)) ^ ℓ - 1)`. -/
theorem isGreatest_spectrum_innerOperator {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    IsGreatest (spectrum ℝ (innerOperator K τ ℓ))
      (1 + 1 / ((1 + τ * hK.isHermitian.isSymm.minEigenvalue) ^ ℓ - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [spectrum_innerOperator_eq_range hK hτ]
  obtain ⟨k_min, hk_min⟩ := exists_eigenvalue_eq_minEigenvalue hK
  refine ⟨⟨k_min, by dsimp only; rw [hk_min]⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hle : τ * hK.isHermitian.isSymm.minEigenvalue ≤ τ * hK.isHermitian.eigenvalues k :=
    mul_le_mul_of_nonneg_left (eigenvalues_mem_Icc_min_max hK k).1 hτ.le
  have hanti := one_div_pow_succ_sub_one_anti (ℓ := ℓ)
    (mul_pos hτ hK.isSymm_minEigenvalue_pos) hle
  linarith

/-- Section 6.1 sum form for the minimum eigenvalue of `J_ℓ`:
`IsLeast (spectrum ℝ (innerOperator K τ ℓ)) (1 + ∑ γ_i / (1 - π_i + τ λ_max(K))).re`. -/
theorem isLeast_spectrum_innerOperator_sum {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    IsLeast (spectrum ℝ (innerOperator K τ ℓ))
      ((1 : ℂ) + ∑ i : Fin ℓ, paradiagGamma ℓ i /
        ((1 : ℂ) - paradiagEig ℓ i + (τ : ℂ) * (hK.isHermitian.isSymm.maxEigenvalue : ℂ))).re := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hsum := one_add_sum_paradiagGamma_div (ℓ := ℓ) (mul_pos hτ hK.maxEigenvalue_pos)
  rw [Complex.ofReal_mul] at hsum
  rw [hsum, Complex.ofReal_re]
  exact isLeast_spectrum_innerOperator hK hτ

/-- Section 6.1 sum form for the maximum eigenvalue of `J_ℓ`:
`IsGreatest (spectrum ℝ (innerOperator K τ ℓ)) (1 + ∑ γ_i / (1 - π_i + τ λ_min(K))).re`. -/
theorem isGreatest_spectrum_innerOperator_sum {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    IsGreatest (spectrum ℝ (innerOperator K τ ℓ))
      ((1 : ℂ) + ∑ i : Fin ℓ, paradiagGamma ℓ i /
        ((1 : ℂ) - paradiagEig ℓ i + (τ : ℂ) * (hK.isHermitian.isSymm.minEigenvalue : ℂ))).re := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hsum := one_add_sum_paradiagGamma_div (ℓ := ℓ) (mul_pos hτ hK.isSymm_minEigenvalue_pos)
  rw [Complex.ofReal_mul] at hsum
  rw [hsum, Complex.ofReal_re]
  exact isGreatest_spectrum_innerOperator hK hτ

/-- Exact minimum eigenvalue of `innerOperatorReal K τ ℓ` in closed form and Section 6.1 sum
form. -/
theorem minEigenvalue_innerOperatorReal_eq {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm.minEigenvalue =
        1 + 1 / ((1 + τ * hK.isHermitian.isSymm.maxEigenvalue) ^ ℓ - 1) ∧
      (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm.minEigenvalue =
        ((1 : ℂ) + ∑ i : Fin ℓ, paradiagGamma ℓ i /
          ((1 : ℂ) - paradiagEig ℓ i +
            (τ : ℂ) * (hK.isHermitian.isSymm.maxEigenvalue : ℂ))).re := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hspec : spectrum ℝ (innerOperatorReal K τ ℓ) = spectrum ℝ (innerOperator K τ ℓ) := by
    rw [spectrum_innerOperatorReal_eq_range hK hτ, spectrum_innerOperator_eq_range hK hτ]
  have hmin : (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm.minEigenvalue =
      1 + 1 / ((1 + τ * hK.isHermitian.isSymm.maxEigenvalue) ^ ℓ - 1) :=
    isSymm_minEigenvalue_eq_of_isLeast
      (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm
      (hspec ▸ isLeast_spectrum_innerOperator hK hτ)
  have hsum := one_add_sum_paradiagGamma_div (ℓ := ℓ) (mul_pos hτ hK.maxEigenvalue_pos)
  rw [Complex.ofReal_mul] at hsum
  exact ⟨hmin, by rw [hmin, hsum, Complex.ofReal_re]⟩

/-- Exact maximum eigenvalue of `innerOperatorReal K τ ℓ` in closed form and Section 6.1 sum
form. -/
theorem maxEigenvalue_innerOperatorReal_eq {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm.maxEigenvalue =
        1 + 1 / ((1 + τ * hK.isHermitian.isSymm.minEigenvalue) ^ ℓ - 1) ∧
      (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm.maxEigenvalue =
        ((1 : ℂ) + ∑ i : Fin ℓ, paradiagGamma ℓ i /
          ((1 : ℂ) - paradiagEig ℓ i +
            (τ : ℂ) * (hK.isHermitian.isSymm.minEigenvalue : ℂ))).re := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hspec : spectrum ℝ (innerOperatorReal K τ ℓ) = spectrum ℝ (innerOperator K τ ℓ) := by
    rw [spectrum_innerOperatorReal_eq_range hK hτ, spectrum_innerOperator_eq_range hK hτ]
  have hmax : (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm.maxEigenvalue =
      1 + 1 / ((1 + τ * hK.isHermitian.isSymm.minEigenvalue) ^ ℓ - 1) :=
    isSymm_maxEigenvalue_eq_of_isGreatest
      (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).isHermitian.isSymm
      (hspec ▸ isGreatest_spectrum_innerOperator hK hτ)
  have hsum := one_add_sum_paradiagGamma_div (ℓ := ℓ) (mul_pos hτ hK.isSymm_minEigenvalue_pos)
  rw [Complex.ofReal_mul] at hsum
  exact ⟨hmax, by rw [hmax, hsum, Complex.ofReal_re]⟩

/-- **Theorem `th:alg_galerkin` (`eq:ThAlg`)**: for any SPD matrix `K`, `τ > 0`, and `ℓ ≥ 1`,
`κ(J_ℓ) ≤ 1 + 1 / (τ λ_min(K))`. -/
theorem innerOperator_l2CondNumber_le {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (innerOperator K τ ℓ).l2CondNumber ≤ 1 + 1 / (τ * hK.isHermitian.isSymm.minEigenvalue) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hcond := (innerOperator_posDef (ℓ := ℓ) hK hτ).l2CondNumber_eq_div_of_isLeast_isGreatest
    (isLeast_spectrum_innerOperator hK hτ) (isGreatest_spectrum_innerOperator hK hτ)
  have hnum_pos : 0 < 1 + 1 / ((1 + τ * hK.isHermitian.isSymm.minEigenvalue) ^ ℓ - 1) := by
    have hp := one_div_pow_succ_sub_one_pos (ℓ := ℓ) (mul_pos hτ hK.isSymm_minEigenvalue_pos)
    linarith
  have hden_ge : 1 ≤ 1 + 1 / ((1 + τ * hK.isHermitian.isSymm.maxEigenvalue) ^ ℓ - 1) := by
    have hp := one_div_pow_succ_sub_one_pos (ℓ := ℓ) (mul_pos hτ hK.maxEigenvalue_pos)
    linarith
  have hdiv_le :
      (1 + 1 / ((1 + τ * hK.isHermitian.isSymm.minEigenvalue) ^ ℓ - 1)) /
          (1 + 1 / ((1 + τ * hK.isHermitian.isSymm.maxEigenvalue) ^ ℓ - 1)) ≤
        1 + 1 / ((1 + τ * hK.isHermitian.isSymm.minEigenvalue) ^ ℓ - 1) :=
    div_le_self hnum_pos.le hden_ge
  have hbern := one_div_pow_succ_sub_one_le (ℓ := ℓ) (mul_pos hτ hK.isSymm_minEigenvalue_pos)
  rw [hcond]
  linarith

/-- Spectral condition number bound for `innerOperatorReal K τ ℓ` (real SPD counterpart of
Theorem `th:alg_galerkin`, `eq:ThAlg`). -/
theorem innerOperatorReal_spectralCond_le {n ℓ : ℕ} [NeZero ℓ] [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).spectralCond ≤
      1 + 1 / (τ * hK.isHermitian.isSymm.minEigenvalue) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hmin := (minEigenvalue_innerOperatorReal_eq (ℓ := ℓ) hK hτ).1
  have hmax := (maxEigenvalue_innerOperatorReal_eq (ℓ := ℓ) hK hτ).1
  have hcond_eq : (innerOperatorReal_posDef (ℓ := ℓ) hK hτ).spectralCond =
      (innerOperator K τ ℓ).l2CondNumber := by
    rw [Matrix.PosDef.spectralCond_def, hmin, hmax,
      (innerOperator_posDef (ℓ := ℓ) hK hτ).l2CondNumber_eq_div_of_isLeast_isGreatest
        (isLeast_spectrum_innerOperator hK hτ) (isGreatest_spectrum_innerOperator hK hτ)]
  rw [hcond_eq]
  exact innerOperator_l2CondNumber_le hK hτ

/-! ### 4. Section 6.1: Two-Dimensional Heat Equation (`eq:heat_eq.Ex1`) -/

/-- Stiffness matrix `K = I_n ⊗ T + T ⊗ I_n` (`h = 1 / (n + 1)`) for the 2D Dirichlet heat
equation (`eq:heat_eq.Ex1`, Section 6.1). -/
noncomputable def heat2DK (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  NumericalAnalysis.dirichletLaplacian2DMatrix n n (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))

theorem heat2DK_def (n : ℕ) :
    heat2DK n =
      NumericalAnalysis.dirichletLaplacian2DMatrix n n (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) :=
  by rfl

@[simp, grind =]
theorem heat2DK_apply (n : ℕ) (p q : Fin n × Fin n) :
    heat2DK n p q =
      (if p.2 = q.2 then Matrix.dirichletLaplacian1D n (1 / ((n : ℝ) + 1)) p.1 q.1 else 0) +
        (if p.1 = q.1 then Matrix.dirichletLaplacian1D n (1 / ((n : ℝ) + 1)) p.2 q.2 else 0) := by
  rw [heat2DK_def, NumericalAnalysis.dirichletLaplacian2DMatrix_apply]

/-- The 2D Dirichlet heat-equation stiffness matrix `heat2DK n` is symmetric positive definite. -/
theorem heat2DK_posDef (n : ℕ) : (heat2DK n).PosDef := by
  have hh : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
  rw [heat2DK_def]
  exact NumericalAnalysis.posDef_dirichletLaplacian2DMatrix_of_ne_zero n n (Or.inl hh)

/-- Exact minimum eigenvalue `λ_min(K) = (8 / h²) sin²(π / (2(n + 1)))` (`h = 1 / (n + 1)`) of
`heat2DK n` (Section 6.1, line 1056). -/
theorem heat2DK_minEigenvalue (n : ℕ) (hn : 1 ≤ n) :
    (heat2DK_posDef n).isHermitian.isSymm.minEigenvalue =
      8 * ((n : ℝ) + 1) ^ 2 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
  change (NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix n n
    (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))).minEigenvalue = _
  rw [NumericalAnalysis.minEigenvalue_dirichletLaplacian2DMatrix n n hn hn,
    NumericalAnalysis.dirichletLaplacian2DEig_eq]
  simp only [CharP.cast_eq_zero, zero_add, one_mul, one_div, inv_pow, div_inv_eq_mul]
  ring

/-- Exact maximum eigenvalue `λ_max(K) = (8 / h²) sin²(n π / (2(n + 1)))` of `heat2DK n`. -/
theorem heat2DK_maxEigenvalue (n : ℕ) (hn : 1 ≤ n) :
    (heat2DK_posDef n).isHermitian.isSymm.maxEigenvalue =
      8 * ((n : ℝ) + 1) ^ 2 * Real.sin ((n : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
  change (NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix n n
    (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))).maxEigenvalue = _
  rw [NumericalAnalysis.maxEigenvalue_dirichletLaplacian2DMatrix n n hn hn,
    NumericalAnalysis.dirichletLaplacian2DEig_eq]
  have hnum : (((⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n).1 : ℝ) + 1) = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [hnum]
  simp only [one_div, inv_pow, div_inv_eq_mul]
  ring

/-- `Fin (n * n)`-indexed copy of `heat2DK n` via `finProdFinEquiv` (`n̄ = n²`). -/
noncomputable def heat2DKFin (n : ℕ) : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  (heat2DK n).reindex finProdFinEquiv finProdFinEquiv

theorem heat2DKFin_def (n : ℕ) :
    heat2DKFin n = (heat2DK n).reindex finProdFinEquiv finProdFinEquiv := by rfl

@[simp, grind =]
theorem heat2DKFin_apply (n : ℕ) (a b : Fin (n * n)) :
    heat2DKFin n a b = heat2DK n (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := by rfl

/-- `heat2DKFin n` is symmetric positive definite. -/
theorem heat2DKFin_posDef (n : ℕ) : (heat2DKFin n).PosDef := by
  rw [heat2DKFin_def]
  exact (heat2DK_posDef n).submatrix finProdFinEquiv.symm.injective

private lemma dotProduct_heat2DKFin_eq (n : ℕ) (c : Fin (n * n) → ℝ) :
    dotProduct c (heat2DKFin n *ᵥ c) =
        dotProduct (c ∘ finProdFinEquiv) (heat2DK n *ᵥ (c ∘ finProdFinEquiv)) ∧
      dotProduct c c = dotProduct (c ∘ finProdFinEquiv) (c ∘ finProdFinEquiv) := by
  refine ⟨?_, ?_⟩
  · simp only [dotProduct, Matrix.mulVec, heat2DKFin_apply, Function.comp_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [finProdFinEquiv.symm_apply_apply]
    congr 1
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [finProdFinEquiv.symm_apply_apply]
  · simp only [dotProduct, Function.comp_apply]
    exact (Equiv.sum_comp finProdFinEquiv (fun x ↦ c x * c x)).symm

private lemma dotProduct_heat2DK_eq (n : ℕ) (u : Fin n × Fin n → ℝ) :
    dotProduct u (heat2DK n *ᵥ u) =
        dotProduct (u ∘ finProdFinEquiv.symm) (heat2DKFin n *ᵥ (u ∘ finProdFinEquiv.symm)) ∧
      dotProduct u u =
        dotProduct (u ∘ finProdFinEquiv.symm) (u ∘ finProdFinEquiv.symm) := by
  refine ⟨?_, ?_⟩
  · simp only [dotProduct, Matrix.mulVec, heat2DKFin_apply, Function.comp_apply]
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    exact (Equiv.sum_comp finProdFinEquiv.symm _).symm
  · simp only [dotProduct, Function.comp_apply]
    exact (Equiv.sum_comp finProdFinEquiv.symm (fun p ↦ u p * u p)).symm

/-- Exact minimum eigenvalue of `heat2DKFin n` for `1 ≤ n`. -/
theorem heat2DKFin_minEigenvalue (n : ℕ) (hn : 1 ≤ n) :
    (heat2DKFin_posDef n).isHermitian.isSymm.minEigenvalue =
      8 * ((n : ℝ) + 1) ^ 2 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
  have : Nonempty (Fin (n * n)) := ⟨⟨0, Nat.mul_pos hn hn⟩⟩
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [← heat2DK_minEigenvalue n hn]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu1, heig⟩ :=
      (heat2DK_posDef n).isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    obtain ⟨hq, hnorm⟩ := dotProduct_heat2DK_eq n u
    have hle := (heat2DKFin_posDef n).isHermitian.isSymm.minEigenvalue_mul_dotProduct_le
      (u ∘ finProdFinEquiv.symm)
    rw [← hq, ← hnorm, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one, mul_one] at hle
    exact hle
  · refine (heat2DKFin_posDef n).isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le
      fun c ↦ ?_
    obtain ⟨hq, hnorm⟩ := dotProduct_heat2DKFin_eq n c
    rw [hq, hnorm]
    exact (heat2DK_posDef n).isHermitian.isSymm.minEigenvalue_mul_dotProduct_le
      (c ∘ finProdFinEquiv)

/-- Exact maximum eigenvalue of `heat2DKFin n` for `1 ≤ n`. -/
theorem heat2DKFin_maxEigenvalue (n : ℕ) (hn : 1 ≤ n) :
    (heat2DKFin_posDef n).isHermitian.isSymm.maxEigenvalue =
      8 * ((n : ℝ) + 1) ^ 2 * Real.sin ((n : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2 := by
  have : Nonempty (Fin (n * n)) := ⟨⟨0, Nat.mul_pos hn hn⟩⟩
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [← heat2DK_maxEigenvalue n hn]
  refine le_antisymm ?_ ?_
  · refine (heat2DKFin_posDef n).isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct
      fun c ↦ ?_
    obtain ⟨hq, hnorm⟩ := dotProduct_heat2DKFin_eq n c
    rw [hq, hnorm]
    exact (heat2DK_posDef n).isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul
      (c ∘ finProdFinEquiv)
  · obtain ⟨u, hu1, heig⟩ :=
      (heat2DK_posDef n).isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    obtain ⟨hq, hnorm⟩ := dotProduct_heat2DK_eq n u
    have hle := (heat2DKFin_posDef n).isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul
      (u ∘ finProdFinEquiv.symm)
    rw [← hq, ← hnorm, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one, mul_one] at hle
    exact hle

/-- Specialization of Theorem `th:alg_galerkin` (`eq:ThAlg`) to the 2D Dirichlet heat-equation
stiffness matrix `heat2DKFin n` (`1 ≤ n`, `τ > 0`, `ℓ ≥ 1`). -/
theorem heat2D_innerOperator_l2CondNumber_le {n ℓ : ℕ} [NeZero ℓ] (hn : 1 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) :
    (innerOperator (heat2DKFin n) τ ℓ).l2CondNumber ≤
      1 + 1 / (τ * (8 * ((n : ℝ) + 1) ^ 2 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2)) := by
  have : NeZero (n * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hle := innerOperator_l2CondNumber_le (ℓ := ℓ) (heat2DKFin_posDef n) hτ
  rwa [heat2DKFin_minEigenvalue n hn] at hle

/-- Section 6.1 unit-interval specialization `τ = 1 / ℓ` of the heat-equation condition number
bound `eq:ThAlg`. -/
theorem heat2D_innerOperator_l2CondNumber_unit_time_le {n ℓ : ℕ} [NeZero ℓ] (hn : 1 ≤ n) :
    (innerOperator (heat2DKFin n) (1 / (ℓ : ℝ)) ℓ).l2CondNumber ≤
      1 + (ℓ : ℝ) / (8 * ((n : ℝ) + 1) ^ 2 * Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2) := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hle := heat2D_innerOperator_l2CondNumber_le (ℓ := ℓ) hn (one_div_pos.mpr hℓ)
  simpa [one_div, div_inv_eq_mul, mul_comm, div_eq_mul_inv, mul_assoc] using hle

/-- Extremal eigenvalue specialization for `innerOperator (heat2DKFin n) τ ℓ` (Section 6.1). -/
theorem heat2D_extremal_eigenvalues_innerOperator {n ℓ : ℕ} [NeZero ℓ] (hn : 1 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) :
    IsLeast (spectrum ℝ (innerOperator (heat2DKFin n) τ ℓ))
        (1 + 1 / ((1 + τ * (8 * ((n : ℝ) + 1) ^ 2 *
          Real.sin ((n : ℝ) * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2)) ^ ℓ - 1)) ∧
      IsGreatest (spectrum ℝ (innerOperator (heat2DKFin n) τ ℓ))
        (1 + 1 / ((1 + τ * (8 * ((n : ℝ) + 1) ^ 2 *
          Real.sin (Real.pi / (2 * ((n : ℝ) + 1))) ^ 2)) ^ ℓ - 1)) := by
  have : NeZero (n * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hmin := isLeast_spectrum_innerOperator (ℓ := ℓ) (heat2DKFin_posDef n) hτ
  have hmax := isGreatest_spectrum_innerOperator (ℓ := ℓ) (heat2DKFin_posDef n) hτ
  rw [heat2DKFin_maxEigenvalue n hn] at hmin
  rw [heat2DKFin_minEigenvalue n hn] at hmax
  exact ⟨hmin, hmax⟩

/-! ### 5. Non-Vacuity Witness (`n = 1, ℓ = 2, τ = 1`) -/

/-- Non-vacuity witness for `heat2DKFin 1` (`h = 1 / 2`, `λ_min = 16`, `ℓ = 2`, `τ = 1`): all
hypotheses of Theorem `th:alg_galerkin` and Section 6.1 hold jointly, with
`κ(J₂) = 1 ≤ 17 / 16`. -/
theorem heat2D_fin_one_witness :
    (heat2DKFin 1).PosDef ∧
      (heat2DKFin_posDef 1).isHermitian.isSymm.minEigenvalue = 16 ∧
      (innerOperator (heat2DKFin 1) 1 2).PosDef ∧
      (innerOperator (heat2DKFin 1) 1 2).l2CondNumber ≤ 17 / 16 := by
  have hmin : (heat2DKFin_posDef 1).isHermitian.isSymm.minEigenvalue = 16 := by
    rw [heat2DKFin_minEigenvalue 1 le_rfl]
    have harg : Real.pi / (2 * (((1 : ℕ) : ℝ) + 1)) = Real.pi / 4 := by norm_num
    rw [harg, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hbound : (innerOperator (heat2DKFin 1) 1 2).l2CondNumber ≤ 17 / 16 := by
    have hle := innerOperator_l2CondNumber_le (ℓ := 2) (heat2DKFin_posDef 1) one_pos
    rw [hmin] at hle
    linarith
  exact ⟨heat2DKFin_posDef 1, hmin, innerOperator_posDef (heat2DKFin_posDef 1) one_pos, hbound⟩

end Papers.arxiv_2304_12597
