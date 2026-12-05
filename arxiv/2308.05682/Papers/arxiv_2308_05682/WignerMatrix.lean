module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2308_05682.Defs
import TauCeti.Analysis.Matrix.Cayley
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Spectral and Algebraic Properties of the Wigner Reaction and Heidelberg Scattering Matrices

Core algebraic and spectral properties of the Wigner reaction matrix
$\mathbf{K}(z) = W^{\dagger} (z I_N - H)^{-1} W$ and the Heidelberg scattering matrix
$S = (I_M - i \mathbf{K})(I_M + i \mathbf{K})^{-1}$ in the presence and absence of uniform
absorption $\alpha$.

## Main declarations

- `sum_normSq_sub_mulVec`, `isUnit_sub_of_isHermitian`: quadratic norm decomposition and
  invertibility of $(E + i\alpha) I_N - H$ for Hermitian $H$ and $\alpha \ne 0$.
- `wignerReactionMatrix_star_eq_conjTranspose`, `wignerReactionMatrix_conj_eq_conjTranspose`,
  `wignerReactionMatrix_isHermitian_of_real`: adjoint symmetry under $z \mapsto \bar{z}$ and
  Hermiticity of $\mathbf{K}(E)$ for real spectral parameter $E$.
- `isUnit_one_add_I_smul_of_isHermitian`, `heidelbergScatteringMatrix_mem_unitaryGroup`,
  `heidelbergScatteringMatrix_norm_mulVec_eq`: unitarity and flux conservation of $S$ without
  absorption.
- `wignerReactionMatrix_antiHermitian_part`, `eigenvalue_im_neg_of_absorption`: explicit
  anti-Hermitian part of $\mathbf{K}(E + i\alpha)$ and proof that all eigenvalues of
  $\mathbf{K}(E + i\alpha)$ lie strictly in the lower half-plane ($\mathrm{Im} \mu < 0$)
  when $\alpha > 0$ and the channel couplings satisfy $W^{\dagger} W = \mathrm{diag}(\gamma_c)$ with
  $\gamma_c > 0$.
- `heidelbergScatteringMatrix_contraction_of_dissipative`, `heidelbergScatteringMatrix_contraction`:
  Euclidean norm contraction of the scattering matrix $S$ under absorption.
- `isOrthogonalCoupling_topLeftBasis`, `wignerReactionMatrix_eq_topLeft_resolvent`: reduction of
  $\mathbf{K}(z)$ to the $M \times M$ top-left corner of $(z I_N - H)^{-1}$ for perfectly coupled
  basis channels.
- `tightBindingHamiltonian_isHermitian`, `tightBindingHamiltonian_zero_eq_adjMatrix`,
  `tightBindingHamiltonian_adjMatrix_eq_adjMatrix`: Hermiticity of the tight-binding Hamiltonian
  under $t^*_{r r'} = t_{r' r}$ and reduction to graph adjacency matrices when $V = 0$.
- `wignerReactionMatrix_tightBinding_witness`: explicit $N = 2, M = 1$ joint non-vacuity witness
  verifying Hermiticity, orthogonal coupling, lower-half-plane eigenvalue $\mu = -1 - i$, and
  sub-unitary scattering contraction on a concrete tight-binding graph.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 1, Eqs. `\ref{tightbinding}`, `\ref{1}`, and `\ref{orth}`, and discussion of
  lower-half-plane eigenvalues and corner resolvent minors.

## Formalization notes

- None.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Matrix

private lemma dotProduct_mulVec_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin m → ℂ) (x : Fin n → ℂ) :
    star y ⬝ᵥ (A *ᵥ x) = star (Aᴴ *ᵥ y) ⬝ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar : star (star (A i j)) = A i j := star_star (A i j)
  rw [hstar]
  ring

private lemma dotProduct_conjTranspose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin n → ℂ) (x : Fin m → ℂ) :
    star y ⬝ᵥ (Aᴴ *ᵥ x) = star (A *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma star_mulVec_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (y : Fin n → ℂ) (x : Fin m → ℂ) :
    star (A *ᵥ y) ⬝ᵥ x = star y ⬝ᵥ (Aᴴ *ᵥ x) :=
  (dotProduct_conjTranspose_mulVec A y x).symm

private lemma star_dotProduct_self_eq {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ x = ((∑ i : Fin n, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma re_star_dotProduct_self_eq {n : ℕ} (x : Fin n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin n, ‖x i‖ ^ 2 := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]

private lemma nonsing_inv_mul_of_isUnit {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  calc
    B⁻¹ * A⁻¹ * (A * B) = B⁻¹ * (A⁻¹ * A) * B := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = B⁻¹ * 1 * B := by
      rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
    _ = B⁻¹ * B := by rw [Matrix.mul_one]
    _ = 1 := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)

private lemma isHermitian_sub_ofReal {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (E : ℝ) :
    ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH.eq, Complex.star_def, Complex.conj_ofReal]

/-- Quadratic norm identity
$\|( (E + i\alpha) I_N - H ) x\|_2^2 = \|(E I_N - H) x\|_2^2 + \alpha^2 \|x\|_2^2$
for a Hermitian matrix $H$ and real parameters $E, \alpha$. -/
theorem sum_normSq_sub_mulVec {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (E α : ℝ) (x : Fin N → ℂ) :
    ∑ i : Fin N,
        ‖((((E : ℂ) + (α : ℂ) * Complex.I) •
          (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) i‖ ^ 2 =
      ∑ i : Fin N,
        ‖(((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) i‖ ^ 2 +
      α ^ 2 * ∑ i : Fin N, ‖x i‖ ^ 2 := by
  have hA : ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H).IsHermitian :=
    isHermitian_sub_ofReal hH E
  have hsplit : (((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x =
      (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) +
        ((α : ℂ) * Complex.I) • x := by
    ext i
    simp only [add_smul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  have hcross : (star (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) ⬝ᵥ x).im = 0 := by
    have him := hA.im_star_dotProduct_mulVec_self x
    have hconj :
        star (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) ⬝ᵥ x =
          star (star x ⬝ᵥ (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x)) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hconj, Complex.star_def, Complex.conj_im]
    have him' : (star x ⬝ᵥ (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x)).im = 0 := by
      simpa using him
    rw [him', neg_zero]
  have hterm : ∀ i : Fin N,
      ‖(((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) i +
        ((α : ℂ) * Complex.I) * x i‖ ^ 2 =
      ‖(((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) i‖ ^ 2 +
        α ^ 2 * ‖x i‖ ^ 2 -
        2 * α * (star ((((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) i) * x i).im := by
    intro i
    set u := (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) i
    set v := x i
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have him_sum :
      ∑ i : Fin N, (star ((((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) i) * x i).im =
        (star (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *ᵥ x) ⬝ᵥ x).im := by
    simp [dotProduct, Complex.im_sum]
  rw [him_sum, hcross]
  ring

/-- Invertibility of $(E + i\alpha) I_N - H$ for any Hermitian matrix $H$ and nonzero imaginary
shift $\alpha \ne 0$. -/
theorem isUnit_sub_of_isHermitian {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (E α : ℝ) (hα : α ≠ 0) :
    IsUnit (((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) := by
  have hz : RCLike.im (((E : ℂ) + (α : ℂ) * Complex.I)) ≠ 0 := by
    simpa using hα
  have hunit := hH.isUnit_sub_smul_one_of_im_ne_zero (𝕜 := ℂ) hz
  simpa [neg_sub] using hunit.neg

/-- Conjugate-transpose symmetry $\mathbf{K}(\bar{z}) = \mathbf{K}(z)^{\dagger}$ of the Wigner
reaction matrix for a Hermitian Hamiltonian $H$. -/
theorem wignerReactionMatrix_star_eq_conjTranspose {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (z : ℂ) :
    wignerReactionMatrix H W (star z) = (wignerReactionMatrix H W z)ᴴ := by
  rw [wignerReactionMatrix_def, wignerReactionMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH.eq, Matrix.mul_assoc]

/-- Conjugate-transpose symmetry
$\mathbf{K}(E - i\alpha) = \mathbf{K}(E + i\alpha)^{\dagger}$ of the Wigner reaction matrix. -/
theorem wignerReactionMatrix_conj_eq_conjTranspose {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (E α : ℝ) :
    wignerReactionMatrix H W ((E : ℂ) - (α : ℂ) * Complex.I) =
      (wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I))ᴴ := by
  have hstar : star ((E : ℂ) + (α : ℂ) * Complex.I) = (E : ℂ) - (α : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  rw [← hstar, wignerReactionMatrix_star_eq_conjTranspose hH]

private lemma wignerReactionMatrix_isHermitian_of_real' {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (E : ℝ) :
    (wignerReactionMatrix H W (E : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, ← wignerReactionMatrix_star_eq_conjTranspose hH]
  simp

/-- Hermiticity of the Wigner reaction matrix $\mathbf{K}(E)$ at a real energy $E$. -/
theorem wignerReactionMatrix_isHermitian_of_real {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (E : ℝ)
    (hE : IsUnit ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H)) :
    (wignerReactionMatrix H W (E : ℂ)).IsHermitian := by
  set A := (E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H
  have hAherm : A.IsHermitian := isHermitian_sub_ofReal hH E
  have hinv_herm : (A⁻¹)ᴴ = A⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    calc
      A * (A⁻¹)ᴴ = Aᴴ * (A⁻¹)ᴴ := by rw [hAherm.eq]
      _ = (A⁻¹ * A)ᴴ := (Matrix.conjTranspose_mul A⁻¹ A).symm
      _ = (1 : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
        rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hE)]
      _ = 1 := Matrix.conjTranspose_one
  rw [Matrix.IsHermitian, wignerReactionMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hinv_herm, Matrix.mul_assoc]

/-- Invertibility of $I_M + i \mathbf{K}$ when $\mathbf{K}$ is Hermitian. -/
theorem isUnit_one_add_I_smul_of_isHermitian {M : ℕ} {K : Matrix (Fin M) (Fin M) ℂ}
    (hK : K.IsHermitian) :
    IsUnit ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact hK.isUnit_det_one_add_I_smul

/-- Invertibility of $I_M - i \mathbf{K}$ when $\mathbf{K}$ is Hermitian. -/
theorem isUnit_one_sub_I_smul_of_isHermitian {M : ℕ} {K : Matrix (Fin M) (Fin M) ℂ}
    (hK : K.IsHermitian) :
    IsUnit ((1 : Matrix (Fin M) (Fin M) ℂ) - Complex.I • K) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact hK.isUnit_det_one_sub_I_smul

/-- Flux conservation without absorption: if $\mathbf{K}$ is Hermitian, then the Heidelberg
scattering matrix $S = (I_M - i \mathbf{K})(I_M + i \mathbf{K})^{-1}$ is unitary. -/
theorem heidelbergScatteringMatrix_mem_unitaryGroup {M : ℕ} {K : Matrix (Fin M) (Fin M) ℂ}
    (hK : K.IsHermitian) :
    heidelbergScatteringMatrix K ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  have hnegK : (-K).IsHermitian := hK.neg
  have hEq : heidelbergScatteringMatrix K = Matrix.cayley (-K) := by
    rw [heidelbergScatteringMatrix_def, Matrix.cayley_def]
    simp [sub_eq_add_neg]
  rw [hEq]
  exact hnegK.cayley_mem_unitaryGroup

/-- Euclidean norm preservation $\|S \mathbf{a}\|_2 = \|\mathbf{a}\|_2$ for a Hermitian reaction
matrix $\mathbf{K}$. -/
theorem heidelbergScatteringMatrix_norm_mulVec_eq {M : ℕ} {K : Matrix (Fin M) (Fin M) ℂ}
    (hK : K.IsHermitian) (a : EuclideanSpace ℂ (Fin M)) :
    ‖Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) (heidelbergScatteringMatrix K) a‖ = ‖a‖ := by
  set S := heidelbergScatteringMatrix K
  have hU : Sᴴ * S = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (heidelbergScatteringMatrix_mem_unitaryGroup hK)
  have hsq :
      ‖Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) S a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
      ← re_star_dotProduct_self_eq, ← re_star_dotProduct_self_eq,
      star_mulVec_dotProduct S, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) S a), norm_nonneg a]

private lemma commute_sub_smul_one_conj {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (E α : ℝ) :
    Commute
      (((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H)
      (((E : ℂ) - (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) := by
  set A : Matrix (Fin N) (Fin N) ℂ := (E : ℂ) • 1 - H
  set B : Matrix (Fin N) (Fin N) ℂ := ((α : ℂ) * Complex.I) • 1
  have h1 : (((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) = A + B := by
    dsimp [A, B]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.real_smul]
    split_ifs <;> ring
  have h2 : (((E : ℂ) - (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) = A - B := by
    dsimp [A, B]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.real_smul]
    split_ifs <;> ring
  rw [h1, h2]
  have hcomm : A * B = B * A := ((Commute.one_right A).smul_right _).eq
  change (A + B) * (A - B) = (A - B) * (A + B)
  calc
    (A + B) * (A - B) = A * (A - B) + B * (A - B) := add_mul A B (A - B)
    _ = (A * A - A * B) + (B * A - B * B) := by rw [mul_sub A A B, mul_sub B A B]
    _ = (A * A - B * A) + (A * B - B * B) := by rw [hcomm]
    _ = (A * A + A * B) - (B * A + B * B) := by abel
    _ = A * (A + B) - B * (A + B) := by rw [mul_add A A B, mul_add B A B]
    _ = (A - B) * (A + B) := (sub_mul A B (A + B)).symm

private lemma mul_sub_smul_one_conj_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (E α : ℝ) :
    (((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) *
      (((E : ℂ) - (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) =
    ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
      ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  set A : Matrix (Fin N) (Fin N) ℂ := (E : ℂ) • 1 - H
  set B : Matrix (Fin N) (Fin N) ℂ := ((α : ℂ) * Complex.I) • 1
  have h1 : (((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) = A + B := by
    dsimp [A, B]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.real_smul]
    split_ifs <;> ring
  have h2 : (((E : ℂ) - (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) = A - B := by
    dsimp [A, B]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.real_smul]
    split_ifs <;> ring
  rw [h1, h2, mul_sub, add_mul, add_mul]
  have hcomm : A * B = B * A := ((Commute.one_right A).smul_right _).eq
  rw [hcomm]
  have hsq : B * B = -(((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    dsimp [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← neg_smul]
    congr 1
    calc
      (α : ℂ) * Complex.I * ((α : ℂ) * Complex.I) =
          (α : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = -((α : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
      _ = -((α ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]
      _ = ((-α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hsq, ← sq]
  abel

/-- Explicit anti-Hermitian part
$\mathbf{K}(E + i\alpha) - \mathbf{K}(E + i\alpha)^{\dagger} =
-2 i \alpha W^{\dagger} ((E I_N - H)^2 + \alpha^2 I_N)^{-1} W$
for a Hermitian Hamiltonian $H$ and nonzero absorption $\alpha \ne 0$. -/
theorem wignerReactionMatrix_antiHermitian_part {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (E α : ℝ) (hα : α ≠ 0) :
    wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I) -
        (wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I))ᴴ =
      (-2 * (α : ℂ) * Complex.I) •
        (Wᴴ * (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
          ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * W) := by
  rw [← wignerReactionMatrix_conj_eq_conjTranspose hH, wignerReactionMatrix_def,
    wignerReactionMatrix_def]
  set Zp := ((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H
  set Zm := ((E : ℂ) - (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H
  have hZp : IsUnit Zp := isUnit_sub_of_isHermitian hH E α hα
  have hZm : IsUnit Zm := by
    have h := isUnit_sub_of_isHermitian hH E (-α) (neg_ne_zero.mpr hα)
    simpa [Zm, sub_eq_add_neg] using h
  have hdiff : Zm - Zp = (-2 * (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    dsimp [Zp, Zm]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hinv_diff : Zp⁻¹ - Zm⁻¹ =
      (-2 * (α : ℂ) * Complex.I) • (Zp * Zm)⁻¹ := by
    calc
      Zp⁻¹ - Zm⁻¹ = Zp⁻¹ * (Zm - Zp) * Zm⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul,
          Matrix.nonsing_inv_mul Zp ((Matrix.isUnit_iff_isUnit_det Zp).mp hZp),
          Matrix.one_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Zm ((Matrix.isUnit_iff_isUnit_det Zm).mp hZm), Matrix.mul_one]
      _ = (-2 * (α : ℂ) * Complex.I) • (Zp⁻¹ * Zm⁻¹) := by
        rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (-2 * (α : ℂ) * Complex.I) • (Zm * Zp)⁻¹ := by
        rw [nonsing_inv_mul_of_isUnit hZm hZp]
      _ = (-2 * (α : ℂ) * Complex.I) • (Zp * Zm)⁻¹ := by
        rw [(commute_sub_smul_one_conj H E α).eq]
  calc
    Wᴴ * Zp⁻¹ * W - Wᴴ * Zm⁻¹ * W = (Wᴴ * Zp⁻¹ - Wᴴ * Zm⁻¹) * W := by
      rw [Matrix.sub_mul]
    _ = Wᴴ * (Zp⁻¹ - Zm⁻¹) * W := by
      rw [← Matrix.mul_sub]
    _ = (-2 * (α : ℂ) * Complex.I) • (Wᴴ * (Zp * Zm)⁻¹ * W) := by
      rw [hinv_diff, Matrix.mul_smul, Matrix.smul_mul]
    _ = (-2 * (α : ℂ) * Complex.I) •
          (Wᴴ * (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
            ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * W) := by
      rw [mul_sub_smul_one_conj_eq]

private lemma quadForm_inv_sq_add_sq_eq {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (E α : ℝ) (hα : α ≠ 0) (y : Fin N → ℂ) :
    let Zp := ((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H
    let w := Zp⁻¹ *ᵥ y
    star y ⬝ᵥ
      ((((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
        ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ y) =
      ((∑ i : Fin N, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  intro Zp w
  set Zm := ((E : ℂ) - (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H
  have hZp : IsUnit Zp := isUnit_sub_of_isHermitian hH E α hα
  have hZm : IsUnit Zm := by
    have h := isUnit_sub_of_isHermitian hH E (-α) (neg_ne_zero.mpr hα)
    simpa [Zm, sub_eq_add_neg] using h
  have hZp_conj : Zpᴴ = Zm := by
    dsimp [Zp, Zm]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
    simp [sub_eq_add_neg]
  have hy_eq : Zp *ᵥ w = y := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Zp ((Matrix.isUnit_iff_isUnit_det Zp).mp hZp), Matrix.one_mulVec]
  have hprod_inv :
      (((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
        ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      Zm⁻¹ * Zp⁻¹ := by
    rw [← mul_sub_smul_one_conj_eq H E α, nonsing_inv_mul_of_isUnit hZp hZm]
  rw [hprod_inv, ← Matrix.mulVec_mulVec]
  change star y ⬝ᵥ (Zm⁻¹ *ᵥ w) = _
  rw [← hy_eq, star_mulVec_dotProduct Zp, hZp_conj, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv Zm ((Matrix.isUnit_iff_isUnit_det Zm).mp hZm),
    Matrix.one_mulVec, star_dotProduct_self_eq]

/-- Lower-half-plane eigenvalue bound under absorption: if $H$ is Hermitian, $\alpha > 0$, and
$W^{\dagger} W = \mathrm{diag}(\gamma_c)$ with $\gamma_c > 0$, then every eigenvalue $\mu$ of
$\mathbf{K}(E + i\alpha)$ satisfies $\mathrm{Im} \mu < 0$. -/
theorem eigenvalue_im_neg_of_absorption {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) {W : Matrix (Fin N) (Fin M) ℂ} {γ : Fin M → ℝ}
    {E α : ℝ} (hα : 0 < α) (hW : IsOrthogonalCoupling W γ) (hγ : ∀ c, 0 < γ c)
    {x : Fin M → ℂ} (hx : x ≠ 0) {μ : ℂ}
    (heig : wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I) *ᵥ x = μ • x) :
    μ.im < 0 := by
  set K := wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I)
  have hα_ne : α ≠ 0 := hα.ne'
  have hanti := wignerReactionMatrix_antiHermitian_part hH W E α hα_ne
  have hquad_eig :
      star x ⬝ᵥ ((K - Kᴴ) *ᵥ x) =
        ((2 * μ.im * ∑ c : Fin M, ‖x c‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    rw [Matrix.sub_mulVec, dotProduct_sub, heig, dotProduct_conjTranspose_mulVec K, heig]
    have hsmul1 : star x ⬝ᵥ (μ • x) = μ * (star x ⬝ᵥ x) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hsmul2 : star (μ • x) ⬝ᵥ x = star μ * (star x ⬝ᵥ x) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsmul1, hsmul2, star_dotProduct_self_eq, ← sub_mul]
    have hmu : μ - star μ = (2 * μ.im : ℝ) * Complex.I := by
      rw [Complex.star_def]
      apply Complex.ext <;> simp
      ring
    rw [hmu]
    push_cast
    ring
  set Zp := ((E : ℂ) + (α : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) - H
  set w := Zp⁻¹ *ᵥ (W *ᵥ x)
  have hquad_rhs :
      star x ⬝ᵥ ((K - Kᴴ) *ᵥ x) =
        ((-2 * α * ∑ i : Fin N, ‖w i‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    change star x ⬝ᵥ ((wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I) -
      (wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I))ᴴ) *ᵥ x) = _
    rw [hanti, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hsmul :
        star x ⬝ᵥ ((-2 * (α : ℂ) * Complex.I) •
          (Wᴴ *ᵥ ((((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
            ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ (W *ᵥ x)))) =
        (-2 * (α : ℂ) * Complex.I) *
          (star (W *ᵥ x) ⬝ᵥ
            ((((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
              ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ (W *ᵥ x))) := by
      rw [dotProduct_smul, dotProduct_conjTranspose_mulVec W, smul_eq_mul]
    rw [hsmul, quadForm_inv_sq_add_sq_eq hH E α hα_ne (W *ᵥ x)]
    push_cast
    ring
  have him_eq : 2 * μ.im * ∑ c : Fin M, ‖x c‖ ^ 2 = -2 * α * ∑ i : Fin N, ‖w i‖ ^ 2 := by
    have h := congrArg Complex.im (hquad_eig.symm.trans hquad_rhs)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at h
    exact h
  have hx_pos : 0 < ∑ c : Fin M, ‖x c‖ ^ 2 := by
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun c _ ↦ sq_nonneg _)
      ⟨c₀, Finset.mem_univ c₀, sq_pos_of_pos (norm_pos_iff.mpr hc₀)⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hZp : IsUnit Zp := isUnit_sub_of_isHermitian hH E α hα_ne
    have hWx : W *ᵥ x = 0 := by
      calc
        W *ᵥ x = (Zp * Zp⁻¹) *ᵥ (W *ᵥ x) := by
          rw [Matrix.mul_nonsing_inv Zp ((Matrix.isUnit_iff_isUnit_det Zp).mp hZp),
            Matrix.one_mulVec]
        _ = Zp *ᵥ (Zp⁻¹ *ᵥ (W *ᵥ x)) := (Matrix.mulVec_mulVec (W *ᵥ x) Zp Zp⁻¹).symm
        _ = Zp *ᵥ w := rfl
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hWhWx : (Wᴴ * W) *ᵥ x = 0 := by
      rw [← Matrix.mulVec_mulVec, hWx, Matrix.mulVec_zero]
    rw [(isOrthogonalCoupling_def W γ).mp hW] at hWhWx
    apply hx
    ext c
    have hc := congrFun hWhWx c
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hc
    exact hc.resolve_left (hγ c).ne'
  have hw_pos : 0 < ∑ i : Fin N, ‖w i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  nlinarith

private lemma one_sub_I_smul_conjTranspose_diff {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K)ᴴ *
        ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K) -
      ((1 : Matrix (Fin M) (Fin M) ℂ) - Complex.I • K)ᴴ *
        ((1 : Matrix (Fin M) (Fin M) ℂ) - Complex.I • K) =
    (2 * Complex.I) • (K - Kᴴ) := by
  have h1 : ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K)ᴴ = 1 - Complex.I • Kᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
    simp [sub_eq_add_neg]
  have h2 : ((1 : Matrix (Fin M) (Fin M) ℂ) - Complex.I • K)ᴴ = 1 + Complex.I • Kᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
    simp
  rw [h1, h2]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
  have hsum :
      ∑ k : Fin M,
          (((if i = k then (1 : ℂ) else 0) - Complex.I * star (K k i)) *
              ((if k = j then (1 : ℂ) else 0) + Complex.I * K k j) -
            ((if i = k then (1 : ℂ) else 0) + Complex.I * star (K k i)) *
              ((if k = j then (1 : ℂ) else 0) - Complex.I * K k j)) =
        (2 * Complex.I) * (K i j - star (K j i)) := by
    have hterm :
        (fun k : Fin M ↦
          (((if i = k then (1 : ℂ) else 0) - Complex.I * star (K k i)) *
              ((if k = j then (1 : ℂ) else 0) + Complex.I * K k j) -
            ((if i = k then (1 : ℂ) else 0) + Complex.I * star (K k i)) *
              ((if k = j then (1 : ℂ) else 0) - Complex.I * K k j))) =
        fun k : Fin M ↦
          (2 * Complex.I) * ((if i = k then (1 : ℂ) else 0) * K k j) -
            (2 * Complex.I) * (star (K k i) * (if k = j then (1 : ℂ) else 0)) := by
      ext k
      ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    simp only [↓reduceIte, one_mul, mul_one]
    ring
  simpa only [← Finset.sum_sub_distrib] using hsum

/-- Non-negativity of $\mathrm{Re}\langle x, (I_M - S^{\dagger} S) x\rangle$ for any
dissipative reaction matrix $\mathbf{K}$ satisfying
$\mathrm{Re}(i \langle y, (\mathbf{K} - \mathbf{K}^{\dagger}) y\rangle) \ge 0$. -/
theorem re_dotProduct_one_sub_conjTranspose_mul_nonneg {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℂ}
    (hunit : IsUnit ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K))
    (hdiss : ∀ y : Fin M → ℂ, 0 ≤ (Complex.I * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y))).re)
    (x : Fin M → ℂ) :
    0 ≤ (star x ⬝ᵥ (((1 : Matrix (Fin M) (Fin M) ℂ) -
      (heidelbergScatteringMatrix K)ᴴ * heidelbergScatteringMatrix K) *ᵥ x)).re := by
  set P := (1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K
  set Q := (1 : Matrix (Fin M) (Fin M) ℂ) - Complex.I • K
  set y := P⁻¹ *ᵥ x
  have hx : P *ᵥ y = x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hunit), Matrix.one_mulVec]
  have hSx : heidelbergScatteringMatrix K *ᵥ x = Q *ᵥ y := by
    rw [heidelbergScatteringMatrix_def]
    change (Q * P⁻¹) *ᵥ x = Q *ᵥ (P⁻¹ *ᵥ x)
    rw [← Matrix.mulVec_mulVec]
  have hquad :
      star x ⬝ᵥ (((1 : Matrix (Fin M) (Fin M) ℂ) -
        (heidelbergScatteringMatrix K)ᴴ * heidelbergScatteringMatrix K) *ᵥ x) =
      (2 * Complex.I) * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      dotProduct_conjTranspose_mulVec (heidelbergScatteringMatrix K), hSx, ← hx]
    have hlhs :
        star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) - star (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) =
          star y ⬝ᵥ ((Pᴴ * P - Qᴴ * Q) *ᵥ y) := by
      calc
        star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) - star (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y)
          = star y ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ y)) - star y ⬝ᵥ (Qᴴ *ᵥ (Q *ᵥ y)) := by
            rw [star_mulVec_dotProduct P, star_mulVec_dotProduct Q]
        _ = star y ⬝ᵥ ((Pᴴ * P) *ᵥ y) - star y ⬝ᵥ ((Qᴴ * Q) *ᵥ y) := by
            rw [← Matrix.mulVec_mulVec y Pᴴ P, ← Matrix.mulVec_mulVec y Qᴴ Q]
        _ = star y ⬝ᵥ ((Pᴴ * P - Qᴴ * Q) *ᵥ y) := by
            rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    rw [hlhs]
    dsimp [P, Q]
    rw [one_sub_I_smul_conjTranspose_diff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hquad]
  have hre : ((2 * Complex.I) * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y))).re =
      2 * (Complex.I * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y))).re := by
    have hassoc : (2 * Complex.I) * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y)) =
        ((2 : ℝ) : ℂ) * (Complex.I * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y))) := by
      push_cast; ring
    rw [hassoc, Complex.re_ofReal_mul]
  rw [hre]
  linarith [hdiss y]

/-- Euclidean contraction $\|S x\|_2 \le \|x\|_2$ of the Heidelberg scattering matrix for any
dissipative reaction matrix $\mathbf{K}$. -/
theorem heidelbergScatteringMatrix_contraction_of_dissipative {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℂ}
    (hunit : IsUnit ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K))
    (hdiss : ∀ y : Fin M → ℂ, 0 ≤ (Complex.I * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y))).re)
    (x : EuclideanSpace ℂ (Fin M)) :
    ‖Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) (heidelbergScatteringMatrix K) x‖ ≤ ‖x‖ := by
  set S := heidelbergScatteringMatrix K
  have hnonneg := re_dotProduct_one_sub_conjTranspose_mul_nonneg hunit hdiss (WithLp.ofLp x)
  have hdiff :
      (star (WithLp.ofLp x) ⬝ᵥ (((1 : Matrix (Fin M) (Fin M) ℂ) - Sᴴ * S) *ᵥ WithLp.ofLp x)).re =
      ‖x‖ ^ 2 - ‖Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) S x‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      dotProduct_conjTranspose_mulVec S, Complex.sub_re,
      re_star_dotProduct_self_eq, re_star_dotProduct_self_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) S x), norm_nonneg x]

private lemma dissipativity_wignerReactionMatrix {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (E α : ℝ) (hα : 0 ≤ α) :
    let K := wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I)
    ∀ y : Fin M → ℂ, 0 ≤ (Complex.I * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y))).re := by
  intro K y
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hKherm : K.IsHermitian := by
      dsimp [K]
      simp only [zero_mul, add_zero]
      exact wignerReactionMatrix_isHermitian_of_real' hH W E
    simp [hKherm.eq]
  · have hanti := wignerReactionMatrix_antiHermitian_part hH W E α hα_pos.ne'
    have hquad :
        star y ⬝ᵥ ((K - Kᴴ) *ᵥ y) =
          ((-2 * α * ∑ i : Fin N,
            ‖((((E : ℂ) + (α : ℂ) * Complex.I) •
              (1 : Matrix (Fin N) (Fin N) ℂ) - H)⁻¹ *ᵥ (W *ᵥ y)) i‖ ^ 2 : ℝ) : ℂ) *
            Complex.I := by
      dsimp [K]
      rw [hanti, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hsmul :
          star y ⬝ᵥ ((-2 * (α : ℂ) * Complex.I) •
            (Wᴴ *ᵥ ((((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
              ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ (W *ᵥ y)))) =
          (-2 * (α : ℂ) * Complex.I) *
            (star (W *ᵥ y) ⬝ᵥ
              ((((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H) ^ 2 +
                ((α ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ (W *ᵥ y))) := by
        rw [dotProduct_smul, dotProduct_conjTranspose_mulVec W, smul_eq_mul]
      rw [hsmul, quadForm_inv_sq_add_sq_eq hH E α hα_pos.ne' (W *ᵥ y)]
      push_cast
      ring
    rw [hquad]
    set S_norm : ℝ :=
      ∑ i : Fin N,
        ‖((((E : ℂ) + (α : ℂ) * Complex.I) •
          (1 : Matrix (Fin N) (Fin N) ℂ) - H)⁻¹ *ᵥ (W *ᵥ y)) i‖ ^ 2
    have hprod :
        Complex.I * (((-2 * α * S_norm : ℝ) : ℂ) * Complex.I) =
          ((2 * α * S_norm : ℝ) : ℂ) := by
      push_cast
      calc
        Complex.I * (-2 * (α : ℂ) * (S_norm : ℂ) * Complex.I) =
            -(Complex.I * Complex.I) * (2 * (α : ℂ) * (S_norm : ℂ)) := by ring
        _ = 2 * (α : ℂ) * (S_norm : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hprod, Complex.ofReal_re]
    exact mul_nonneg (mul_nonneg (by norm_num) hα_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Invertibility of $I_M + i \mathbf{K}(E + i\alpha)$ for a Hermitian Hamiltonian $H$ and
nonnegative absorption $\alpha \ge 0$. -/
theorem isUnit_one_add_I_smul_wignerReactionMatrix {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (E α : ℝ) (hα : 0 ≤ α) :
    IsUnit ((1 : Matrix (Fin M) (Fin M) ℂ) +
      Complex.I • wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I)) := by
  set K := wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I)
  have hdiss := dissipativity_wignerReactionMatrix hH W E α hα
  by_contra hnot
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hnot
  obtain ⟨y, hy_ne, hy⟩ := hnot
  have hKy : K *ᵥ y = Complex.I • y := by
    have h0 : y + Complex.I • (K *ᵥ y) = 0 := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hy
    have h1 : Complex.I • (K *ᵥ y) = -y := eq_neg_of_add_eq_zero_right h0
    calc
      K *ᵥ y = (-Complex.I) • (Complex.I • (K *ᵥ y)) := by
        rw [smul_smul]; simp
      _ = (-Complex.I) • (-y) := by rw [h1]
      _ = Complex.I • y := by simp
  have hKhy : star y ⬝ᵥ (Kᴴ *ᵥ y) = -Complex.I * (star y ⬝ᵥ y) := by
    rw [dotProduct_conjTranspose_mulVec K, hKy]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_I, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hK_quad : star y ⬝ᵥ (K *ᵥ y) = Complex.I * (star y ⬝ᵥ y) := by
    rw [hKy]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hre_nonpos : (Complex.I * (star y ⬝ᵥ ((K - Kᴴ) *ᵥ y))).re =
      -2 * ∑ c : Fin M, ‖y c‖ ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hK_quad, hKhy, star_dotProduct_self_eq]
    set S_y : ℝ := ∑ c : Fin M, ‖y c‖ ^ 2
    have hcalc : Complex.I * (Complex.I * (S_y : ℂ) - -Complex.I * (S_y : ℂ)) =
        ((-2 * S_y : ℝ) : ℂ) := by
      push_cast
      calc
        Complex.I * (Complex.I * (S_y : ℂ) - -Complex.I * (S_y : ℂ)) =
            2 * (Complex.I * Complex.I) * (S_y : ℂ) := by ring
        _ = -2 * (S_y : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hcalc, Complex.ofReal_re]
  have hsum_pos : 0 < ∑ c : Fin M, ‖y c‖ ^ 2 := by
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun c _ ↦ sq_nonneg _)
      ⟨c₀, Finset.mem_univ c₀, sq_pos_of_pos (norm_pos_iff.mpr hc₀)⟩
  linarith [hdiss y]

/-- Sub-unitarity (Euclidean contraction) $\|S(\mathbf{K}(E + i\alpha)) x\|_2 \le \|x\|_2$
of the Heidelberg scattering matrix in an absorptive system ($H$ Hermitian, $\alpha \ge 0$). -/
theorem heidelbergScatteringMatrix_contraction {N M : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (W : Matrix (Fin N) (Fin M) ℂ) (E α : ℝ) (hα : 0 ≤ α)
    (x : Fin M → ℂ) :
    ‖WithLp.toLp 2
      (heidelbergScatteringMatrix
        (wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I)) *ᵥ x)‖ ≤
      ‖WithLp.toLp 2 x‖ := by
  have hunit := isUnit_one_add_I_smul_wignerReactionMatrix hH W E α hα
  have hdiss := dissipativity_wignerReactionMatrix hH W E α hα
  have hclm :=
    heidelbergScatteringMatrix_contraction_of_dissipative hunit hdiss (WithLp.toLp 2 x)
  simpa [Matrix.toEuclideanCLM_toLp] using hclm

/-- Basis-vector coupling $W_{i, c} = \delta_{i, c}$ ($M \le N$) satisfies the channel orthogonality
condition $W^{\dagger} W = I_M$ with unit coupling strengths $\gamma_c = 1$. -/
theorem isOrthogonalCoupling_topLeftBasis {N M : ℕ} (hMN : M ≤ N) :
    IsOrthogonalCoupling
      (Matrix.of fun (i : Fin N) (c : Fin M) ↦ if (i : ℕ) = (c : ℕ) then (1 : ℂ) else 0)
      (fun _ ↦ 1) := by
  rw [isOrthogonalCoupling_def]
  ext c c'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Complex.ofReal_one]
  let ic : Fin N := ⟨c, Nat.lt_of_lt_of_le c.2 hMN⟩
  rw [Finset.sum_eq_single ic]
  · simp only [ic, ↓reduceIte, star_one, one_mul]
    by_cases hcc' : c = c'
    · subst hcc'; simp
    · have hne : (c : ℕ) ≠ (c' : ℕ) := fun h ↦ hcc' (Fin.ext h)
      simp [hcc', hne]
  · intro i _ hic
    have hne : (i : ℕ) ≠ (c : ℕ) := fun h ↦ hic (Fin.ext h)
    simp [hne]
  · intro hic
    exact False.elim (hic (Finset.mem_univ ic))

/-- Corner resolvent minor identity: when $M \le N$ and the coupling vectors $W_c$ are the first
$M$ standard basis vectors of $\mathbb{C}^N$, the Wigner reaction matrix $\mathbf{K}(z)$ equals
the $M \times M$ top-left submatrix of the resolvent $(z I_N - H)^{-1}$. -/
theorem wignerReactionMatrix_eq_topLeft_resolvent {N M : ℕ} (hMN : M ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (c c' : Fin M) :
    wignerReactionMatrix
        (W := Matrix.of fun (i : Fin N) (c : Fin M) ↦ if (i : ℕ) = (c : ℕ) then (1 : ℂ) else 0)
        H z c c' =
      ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - H)⁻¹)
        ⟨c, Nat.lt_of_lt_of_le c.2 hMN⟩ ⟨c', Nat.lt_of_lt_of_le c'.2 hMN⟩ := by
  rw [wignerReactionMatrix_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  let ic : Fin N := ⟨c, Nat.lt_of_lt_of_le c.2 hMN⟩
  let ic' : Fin N := ⟨c', Nat.lt_of_lt_of_le c'.2 hMN⟩
  rw [Finset.sum_eq_single ic']
  · simp only [ic', ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single ic]
    · simp [ic]
    · intro i _ hic
      have hne : (i : ℕ) ≠ (c : ℕ) := fun h ↦ hic (Fin.ext h)
      simp [hne]
    · intro hic
      exact False.elim (hic (Finset.mem_univ ic))
  · intro j _ hjc'
    have hne : (j : ℕ) ≠ (c' : ℕ) := fun h ↦ hjc' (Fin.ext h)
    simp [hne]
  · intro hjc'
    exact False.elim (hjc' (Finset.mem_univ ic'))

/-- Hermiticity of the tight-binding Hamiltonian Eq. `\ref{tightbinding}`: if the hopping
amplitudes satisfy $t^*_{r r'} = t_{r' r}$ along every edge of $G$, then $H = H^{\dagger}$. -/
theorem tightBindingHamiltonian_isHermitian {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (V : Fin N → ℝ) {t : Fin N → Fin N → ℂ}
    (ht : ∀ i j, G.Adj i j → star (t i j) = t j i) :
    (tightBindingHamiltonian G V t).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, tightBindingHamiltonian_apply, tightBindingHamiltonian_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hij, ite_eq_right hji]
    by_cases hadj : G.Adj i j
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
      exact ht j i hadj.symm
    · have hadj' : ¬G.Adj j i := fun h ↦ hadj h.symm
      rw [ite_eq_right hadj, ite_eq_right hadj', star_zero]

/-- Quantum-graph adjacency specialization of Eq. `\ref{tightbinding}`: with $V = 0$ and unit
nearest-neighbor hoppings $t = 1$, `tightBindingHamiltonian` equals `G.adjMatrix ℂ`. -/
theorem tightBindingHamiltonian_zero_eq_adjMatrix {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    tightBindingHamiltonian G 0 (fun _ _ ↦ 1) = G.adjMatrix ℂ := by
  ext i j
  rw [tightBindingHamiltonian_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_right (G.loopless.irrefl i)]
    simp
  · rw [ite_eq_right hij]

/-- Adjacency-matrix specialization of Eq. `\ref{tightbinding}`: with $V = 0$ and hopping matrix
$t = G.\mathrm{adjMatrix}\;\mathbb{C}$, `tightBindingHamiltonian` equals `G.adjMatrix ℂ`. -/
theorem tightBindingHamiltonian_adjMatrix_eq_adjMatrix {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    tightBindingHamiltonian G 0 (fun i j ↦ G.adjMatrix ℂ i j) = G.adjMatrix ℂ := by
  ext i j
  rw [tightBindingHamiltonian_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_right (G.loopless.irrefl i)]
    simp
  · rw [ite_eq_right hij]
    by_cases hadj : G.Adj i j
    · rw [ite_eq_left hadj, ite_eq_left hadj]
    · rw [ite_eq_right hadj, ite_eq_right hadj]

/-- Joint non-vacuity witness for the tight-binding Hamiltonian, Wigner reaction matrix,
lower-half-plane eigenvalue bound (`eigenvalue_im_neg_of_absorption`), and scattering matrix
contraction (`heidelbergScatteringMatrix_contraction`) on the complete graph on $N = 2$ sites
with $M = 1$ channel, $\gamma = 2$, $E = 0$, $\alpha = 1$, and eigenvalue $\mu = -1 - i$. -/
theorem wignerReactionMatrix_tightBinding_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let H := tightBindingHamiltonian G 0 (fun _ _ ↦ 1)
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ 2
    let μ : ℂ := -1 - Complex.I
    let x : Fin 1 → ℂ := fun _ ↦ 1
    H.IsHermitian ∧ IsOrthogonalCoupling W γ ∧ (∀ c, 0 < γ c) ∧
      wignerReactionMatrix H W ((0 : ℂ) + (1 : ℂ) * Complex.I) *ᵥ x = μ • x ∧
      μ.im < 0 ∧
      ‖WithLp.toLp 2
        (heidelbergScatteringMatrix (wignerReactionMatrix H W ((0 : ℂ) + (1 : ℂ) * Complex.I)) *ᵥ
          x)‖ ≤
        ‖WithLp.toLp 2 x‖ := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set H := tightBindingHamiltonian G 0 (fun _ _ ↦ 1)
  set W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  set γ : Fin 1 → ℝ := fun _ ↦ 2
  set μ : ℂ := -1 - Complex.I
  set x : Fin 1 → ℂ := fun _ ↦ 1
  have hH : H.IsHermitian := tightBindingHamiltonian_isHermitian G 0 fun _ _ _ ↦ by simp
  have hW : IsOrthogonalCoupling W γ := by
    rw [isOrthogonalCoupling_def]
    ext c c'
    fin_cases c; fin_cases c'
    simp [W, γ, Matrix.mul_apply]
  have hγ : ∀ c, 0 < γ c := fun _ ↦ by dsimp [γ]; norm_num
  let invZ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (-Complex.I / 2 : ℂ) else (-1 / 2 : ℂ)
  have hZ_inv : (((0 : ℂ) + (1 : ℂ) * Complex.I) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) - H)⁻¹ = invZ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, invZ, Matrix.mul_apply, Fin.sum_univ_two, G] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have heig : wignerReactionMatrix H W ((0 : ℂ) + (1 : ℂ) * Complex.I) *ᵥ x = μ • x := by
    ext c
    fin_cases c
    rw [wignerReactionMatrix_def, hZ_inv]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, invZ, W, μ, x]
    norm_num; ring
  have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  have him : μ.im < 0 := eigenvalue_im_neg_of_absorption hH zero_lt_one hW hγ hx heig
  have hcontr := heidelbergScatteringMatrix_contraction hH W 0 1 zero_le_one x
  exact ⟨hH, hW, hγ, heig, him, hcontr⟩

end

end Papers.arxiv_2308_05682
